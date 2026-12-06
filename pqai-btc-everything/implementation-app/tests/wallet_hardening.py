"""Run with python3 tests/wallet_hardening.py. Uses only dummy vaults and synthetic transactions."""
import io
import json
import multiprocessing
import os
import sys
import tempfile
import threading
import subprocess
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qsb2 import cli
from tools import pqsb_app as app, pqsb_cli as wizard


class DummyTx:
    def txid(self): return 'a' * 64
    def serialize(self): return b'dummy signed transaction'


def hold_signer(lock, entered, release):
    def build(args, data):
        entered.set()
        if not release.wait(10): raise RuntimeError('test timed out')
        return DummyTx()
    cli._sign_once(SimpleNamespace(file=lock), build)


def crash_before_publish(lock):
    write = cli._atomic_private_write
    def interrupted(path, text):
        if path == cli._spend_path(lock): os._exit(73)
        write(path, text)
    with patch.object(cli, '_atomic_private_write', interrupted):
        cli._sign_once(SimpleNamespace(file=lock), lambda *_: DummyTx())


class SpendTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.lock = Path(tmp.name) / 'LOCK.json'
        self.lock.write_text('{"spent_by":null}')
        self.out = self.lock.with_name('LOCK.spend.hex')
        self.args = SimpleNamespace(file=str(self.lock))
        self.ctx = multiprocessing.get_context('spawn')

    def test_competing_processes_cannot_enter_either_signer(self):
        entered, release = self.ctx.Event(), self.ctx.Event()
        child = self.ctx.Process(target=hold_signer, args=(str(self.lock), entered, release))
        child.start()
        try:
            self.assertTrue(entered.wait(10))
            for command in (cli.cmd_legacy_spend, cli.cmd_p2wsh_spend):
                with self.assertRaisesRegex(SystemExit, 'reserve'):
                    command(self.args)
        finally:
            release.set()
            child.join(15)
        self.assertEqual(child.exitcode, 0)
        self.assertEqual(self.out.read_text().strip(), DummyTx().serialize().hex())

    def test_interrupted_publication_restores_the_original_bytes(self):
        child = self.ctx.Process(target=crash_before_publish, args=(str(self.lock),))
        child.start()
        child.join(15)
        self.assertEqual(child.exitcode, 73)
        self.assertFalse(self.out.exists())
        self.assertEqual(json.loads(self.lock.read_text())['spent_by'], DummyTx().txid())
        with self.assertRaisesRegex(SystemExit, 'restored'):
            cli._sign_once(self.args, lambda *_: self.fail('signed again'))
        self.assertEqual(self.out.read_text().strip(), DummyTx().serialize().hex())
        with self.assertRaisesRegex(SystemExit, 'already has a spend'):
            cli.cmd_p2wsh_spend(self.args)

    def test_existing_legacy_output_or_marker_refuses_even_if_force_requested(self):
        self.args.force = True
        self.out.write_text('original')
        with self.assertRaisesRegex(SystemExit, 'already exists'):
            cli.cmd_legacy_spend(self.args)
        self.assertEqual(self.out.read_text(), 'original')
        self.out.unlink()
        self.lock.write_text('{"spent_by":"old"}')
        with self.assertRaisesRegex(SystemExit, 'already has a spend'):
            cli.cmd_legacy_spend(self.args)

    def test_mainnet_missing_verifier_refuses_both_modes_before_signing(self):
        self.lock.write_text('{"network":"main","spent_by":null}')
        self.args.funding = 'funding.hex'
        with patch.object(cli.check, 'VERIFIER', str(self.lock.with_name('missing-verifier'))):
            for command in (cli.cmd_legacy_spend, cli.cmd_p2wsh_spend):
                with self.assertRaisesRegex(SystemExit, 'verifier'):
                    command(self.args)
        self.assertIsNone(json.loads(self.lock.read_text())['spent_by'])
        self.assertFalse(self.out.exists())

    def test_rejected_build_can_be_retried(self):
        with self.assertRaisesRegex(ValueError, 'fee'):
            cli._sign_once(self.args, Mock(side_effect=ValueError('fee')))
        self.assertFalse(self.out.exists())
        cli._sign_once(self.args, lambda *_: DummyTx())
        self.assertTrue(self.out.is_file())


class WalletTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.a, self.b = (Path(tmp.name) / v for v in ('A', 'B'))
        self.a.mkdir()
        self.b.mkdir()
        state = patch.dict(app.STATE, home=tmp.name, folder=str(self.a), network='main', mode='segwit', level='80')
        state.start()
        self.addCleanup(state.stop)

    def test_mainnet_vault_is_not_made_without_the_verifier(self):
        with patch.object(app.check, 'VERIFIER', str(self.a / 'missing-verifier')), patch.object(app, 'run_job') as queue:
            with self.assertRaisesRegex(ValueError, 'verifier'):
                app.api_new({})
            queue.assert_not_called()
            app.STATE['network'] = 'regtest'                 # a regtest vault needs none
            app.api_new({})
            queue.assert_called_once()

    def test_wizard_checks_existing_network_before_reusing_folder(self):
        (self.b / app.FILES['lock']).write_text('{"network":"regtest"}')
        for metadata in ('legacy 92 regtest', 'legacy 92'):
            (self.b / app.FILES['kind']).write_text(metadata)
            self.assertEqual(app.kind_at(str(self.b)), ('legacy', '92', 'regtest'))
            with patch.object(wizard, 'A', app), patch.object(wizard, 'say'), patch.object(wizard, 'ask', return_value=str(self.b)):
                with self.assertRaisesRegex(ValueError, 'network'):
                    wizard.make_lock('legacy', '92')
                self.assertEqual(app.STATE['folder'], str(self.a))
                with patch.dict(app.STATE, network='regtest'):
                    wizard.make_lock('legacy', '92')
                    self.assertEqual(app.STATE['folder'], str(self.b))
                with self.assertRaisesRegex(ValueError, 'network'):
                    wizard.wizard(str(self.b), network='main')
            app.STATE['folder'] = str(self.a)

    def test_deposit_recovers_original_key_after_interrupted_publication(self):
        app.STATE.update(network='regtest', mode='legacy')
        Path(app.path('lock')).write_text('{"network":"regtest"}')
        key_file, public = Path(app.path('deposit_key')), Path(app.path('deposit'))
        commit = cli._atomic_private_write
        def stop_before_address(path, text):
            if Path(path) == public: raise OSError('interrupted')
            commit(path, text)
        with patch.object(cli, '_atomic_private_write', side_effect=stop_before_address), self.assertRaises(OSError):
            app.api_deposit({})
        original = key_file.read_bytes()
        self.assertFalse(public.exists())
        addr = json.loads(original)['address']
        with patch.object(app.secrets, 'randbelow', side_effect=AssertionError('rotated key')):
            self.assertEqual(app.api_deposit({}), {'address': addr})
            self.assertEqual(app.api_deposit({}), {'address': addr})
        self.assertEqual(public.read_text().strip(), addr)
        self.assertEqual(key_file.read_bytes(), original)
        public.write_text(addr[:8])
        self.assertEqual(app.published_deposit(), '')
        self.assertEqual(app.api_deposit({}), {'address': addr})
        self.assertEqual(app.published_deposit(), addr)
        key_file.unlink()
        self.assertEqual(app.published_deposit(), '')
        with self.assertRaisesRegex(ValueError, 'key is missing'):
            app.api_deposit({})
        self.assertFalse(key_file.exists())

    def test_deposit_key_sync_failure_never_publishes_an_address(self):
        app.STATE.update(network='regtest', mode='legacy')
        Path(app.path('lock')).write_text('{"network":"regtest"}')
        with patch.object(os, 'fsync', side_effect=OSError('disk error')), self.assertRaises(OSError):
            app.api_deposit({})
        self.assertFalse(Path(app.path('deposit')).exists())
        self.assertFalse(Path(app.path('deposit_key')).exists())

    def test_mainnet_commands_refuse_unusable_verifier_before_creating_a_file(self):
        invalid = self.b / 'invalid-verifier'
        invalid.write_text('ordinary text')
        for executable in (self.b / 'missing', invalid):
            with patch.object(cli.check, 'VERIFIER', str(executable)):
                for mode in ('p2wsh', 'legacy'):
                    lock = self.a / (mode + '.json')
                    with self.assertRaisesRegex(SystemExit, 'verifier'):
                        cli.main([mode, 'new', str(lock), '--network', 'main'])
                    self.assertFalse(lock.exists())

    def test_verifier_probe_requires_both_verdicts_and_a_successful_exit(self):
        for result in ('1\n1\n', '0\n0\n', '?', ''):
            with patch.object(app.check.subprocess, 'run', return_value=SimpleNamespace(stdout=result)):
                with self.assertRaisesRegex(ValueError, 'verifier'):
                    app.api_new({})
        with patch.object(app.check.subprocess, 'run', side_effect=subprocess.TimeoutExpired('verifier', 5)):
            with self.assertRaisesRegex(ValueError, 'verifier'):
                app.check.require_verifier()
        with patch.object(app.check.subprocess, 'run', return_value=SimpleNamespace(stdout='1\n0\n')) as run:
            app.check.require_verifier()
            self.assertTrue(run.call_args.kwargs['check'])
            self.assertEqual(len(run.call_args.kwargs['input'].splitlines()), 2)

    def test_mainnet_legacy_creation_requires_the_selected_levels_lengths(self):
        lock = str(self.b / 'legacy.json')
        with patch.object(cli.check, 'require_verifier'), patch.object(cli, '_write_secret') as write:
            for lengths in (['59'], ['56', '56', '56', '59']):
                with self.assertRaisesRegex(SystemExit, 'lengths'):
                    cli.main(['legacy', 'new', lock, '--level', '124', '--D', *lengths])
            write.assert_not_called()
            with patch('builtins.print'):
                cli.main(['legacy', 'new', lock, '--level', '124', '--D', '56'])
                cli.main(['legacy', 'new', lock, '--network', 'regtest', '--D', '59'])
            self.assertEqual(write.call_count, 2)

    def test_windows_executable_discovery_and_cpu_selection(self):
        for name in ('bitcoind.exe', 'search_cpu.exe'):
            exe = self.b / name
            exe.touch()
            exe.chmod(0o700)
        # Exercise Windows filename selection on every platform without constructing WindowsPath on POSIX.
        binary_dir = str(self.b)
        with patch.object(os, 'name', 'nt'), patch.dict(os.environ, BITCOIN_BIN=binary_dir), patch.object(app.solver, 'SOLVER_DIR', binary_dir):
            self.assertEqual(app.check.bitcoind(), os.path.join(binary_dir, 'bitcoind.exe'))
            binary = app.solver.default_solver()
            self.assertEqual(binary, os.path.join(binary_dir, 'search_cpu.exe'))
            self.assertTrue(app.solver.is_cpu(binary))
            self.assertFalse(app.solver.is_cpu('search.exe'))
            self.assertEqual(app.build_name(), 'search_cpu')
            with patch.object(cli.legacy_four_solver, 'cpu_has_sha', return_value=True):
                self.assertIsNone(cli.legacy_search_how(None))
            with patch.object(cli.legacy_four_solver, 'cpu_has_sha', return_value=False):
                self.assertEqual(cli.legacy_search_how(None), binary)

    def test_verifier_path_is_the_file_cargo_builds(self):
        self.assertEqual(os.path.basename(app.check.VERIFIER), 'qsb_verify.exe' if os.name == 'nt' else 'qsb_verify')

    def test_new_callback_keeps_original_folder_and_network(self):
        with patch.object(app.check, 'require_verifier'), patch.object(app, 'run_job') as queue:
            app.api_new({})
        app.STATE.update(folder=str(self.b), network='regtest')
        queue.call_args.kwargs['done'](0, ['fund once: abcdefghijklmnop'])
        self.assertEqual((self.a / app.FILES['kind']).read_text().strip(), 'segwit 80 main')
        self.assertEqual((self.a / app.FILES['address']).read_text().strip(), 'abcdefghijklmnop')
        self.assertEqual(list(self.b.iterdir()), [])

    def test_browser_launch_failure_keeps_token_off_browser_command_line(self):
        with patch.object(app.webbrowser, 'open', return_value=False) as launch:
            app.open_in_browser('http://127.0.0.1:8080/?t=test-secret')
        launch.assert_called_once()
        uri = launch.call_args.args[0]
        self.assertTrue(uri.startswith('file:'))
        self.assertNotIn('test-secret', uri)

    def test_busy_or_invalid_settings_leave_selection_unchanged(self):
        change = dict(home=str(self.b), network='main', mode='segwit', level='80')
        before = app.STATE.copy()
        with patch.dict(app.JOB, running=True), self.assertRaisesRegex(ValueError, 'running'):
            app.api_settings(change)
        with self.assertRaises(ValueError):
            app.api_settings(dict(change, level='bogus'))
        self.assertEqual(before, app.STATE)

    def test_request_from_stale_tab_is_rejected_before_action(self):
        action = Mock()
        with self.assertRaisesRegex(ValueError, 'selected vault changed'):
            app.dispatch(action, {'expected_folder': str(self.b)})
        action.assert_not_called()

    def test_switch_during_status_check_and_reorg(self):
        (self.a / app.FILES['spend']).write_text('00')
        entered, release = threading.Event(), threading.Event()
        def delayed(txid):
            entered.set()
            self.assertTrue(release.wait(5))
            return dict(txid=txid, state='mined', height=101)
        with patch.object(app, '_parse', return_value=DummyTx()), patch.object(app, 'tx_status', delayed):
            thread = threading.Thread(target=app.dispatch, args=(app.api_spend_status, {}))
            thread.start()
            try:
                self.assertTrue(entered.wait(5))
                app.dispatch(app.api_settings, dict(folder=str(self.b), network='main', mode='segwit', level='80'))
            finally:
                release.set()
                thread.join(5)
        self.assertFalse((self.b / app.FILES['mined']).exists())
        marker = self.a / app.FILES['mined']
        self.assertEqual(marker.read_text().strip(), DummyTx().txid() + ' 101')
        app.STATE['folder'] = str(self.a)
        for status, present in [('unknown', True), ('mempool', False)]:
            with patch.object(app, '_parse', return_value=DummyTx()), patch.object(app, 'tx_status', return_value={'state': status}):
                app.api_spend_status({})
            self.assertEqual(marker.exists(), present)

    def test_status_requires_a_boolean_and_integer_height(self):
        for response in [{'confirmed': 'false'}, {'confirmed': True, 'block_height': True}]:
            with patch.object(app.urllib.request, 'urlopen', return_value=io.BytesIO(json.dumps(response).encode())):
                self.assertEqual(app.tx_status('a' * 64)['state'], 'unknown')

    def test_index_embedding_keeps_markup_as_json(self):
        note = 'HTML documentation: <!-- example <script> example'
        idx = dict(version=1, entries=[], load_note=note)
        with patch.object(app, 'explorer_index', return_value=(json.dumps(idx).encode(), None)):
            page = app.explorer_page()
        data = page.split('<script id="data" type="application/json">')[1].split('</script>')[0]
        self.assertNotIn('<', data)
        self.assertEqual(json.loads(data)['load_note'], note)

    def test_display_keys_serve_only_their_own_sandboxed_pages(self):
        from http.client import HTTPConnection
        from http.server import ThreadingHTTPServer
        with ThreadingHTTPServer(('127.0.0.1', 0), app.Handler) as server:
            thread = threading.Thread(target=server.serve_forever)
            thread.start()
            try:
                for route, key, wrong in [('explorer', app.EXPLORER_KEY, app.EXPLAINER_KEY),
                                          ('explainer', app.EXPLAINER_KEY, app.EXPLORER_KEY)]:
                    conn = HTTPConnection(*server.server_address, timeout=5)
                    with patch.object(app, 'explorer_index', return_value=(b'{"version":1,"entries":[]}', None)):
                        conn.request('GET', f'/{route}?k={key}')
                        with conn.getresponse() as res:
                            self.assertEqual(res.status, 200)
                            self.assertNotIn(app.TOKEN.encode(), res.read())
                            policy = res.getheader('Content-Security-Policy')
                            self.assertIn('sandbox allow-scripts', policy)
                            self.assertNotIn('allow-same-origin', policy)
                            self.assertIn("connect-src 'none'", policy)
                    for url in (f'/{route}?k={wrong}', '/api/state'):
                        conn.request('GET', url, headers={'X-Token': key})
                        with conn.getresponse() as res:
                            self.assertEqual(res.status, 403)
                            res.read()
                    conn.close()
            finally:
                server.shutdown()
                thread.join()

    def test_index_origin_and_redirect_validation(self):
        self.assertFalse(app._index_is_url('http://localhost.example.invalid/data'))
        self.assertTrue(app._index_is_url('http://127.0.0.1:8000/data'))
        req = app.urllib.request.Request('https://example.invalid/index')
        with self.assertRaisesRegex(ValueError, 'origin'):
            app.IndexRedirect().redirect_request(req, None, 302, 'Found', {}, 'http://localhost/private')


if __name__ == '__main__':
    unittest.main()
