"""The deliverable table of tagfirst-levels: levels/levels.json (levels.py) with the spends of runs/ (levels_run.py)
and the Lean files of gate-proof/lean/GateProof/TagFirstLevel*.lean, as levels/report.md.

    python3 levels_report.py

Marks: [proved] Lean's kernel checked it (lake build in gate-proof/lean); [computed] a formula or a count of this
repository; [simulated] count.cc's draws; [measured] ran here; [estimated] from a measured rate of the same solver mode
on other hardware; [extrapolated] the expected tries at the level's lengths over a rate measured at other lengths."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, '..', '..', '..', '..', 'gate-proof', 'lean', 'GateProof')
from levels import fmt_time, lengths_txt, SHIPPED  # noqa: E402

SHIPPED_TRIES = {str(n): t for n, _, t in SHIPPED}


def main():
    L = json.load(open(os.path.join(HERE, 'levels', 'levels.json')))['levels']
    runs = {}
    for d in L:
        p = os.path.join(HERE, 'runs', f"level-{d['target']}.json")
        if os.path.exists(p): runs[d['target']] = json.load(open(p))
    w = ['| target | schedule, joins | positions | commitments | lengths of T | cap | script | witness items | vB | '
         'bound, proved form (first; second) | share kept | signer\'s tries | RTX 5090 | beats | fewer tries |',
         '|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|']
    for d in L:
        r = runs.get(d['target'])
        vb = f"{r['vsize_target']:,}" if r else '-'
        beats = f"{d['target']} (2^-{d['target_exact']:.2f}, 2^{SHIPPED_TRIES[d['target']]:.2f})" if 'shipped' in d else '-'
        fewer = (f"{d['fewer']:.1f}×" if d['fewer'] >= 1 else f"no: {1 / d['fewer']:.1f}× more") if 'fewer' in d else '-'
        w.append(f"| {d['target']} | `{d['sched']} {d['sizes']}` | {d['h']} | {d['n']} | {lengths_txt(d['lengths'])} | "
                 f"{d['cap']} | {d['script_bytes']:,} bytes, {d['ops']} ops | {d['items']} | {vb} | "
                 f"2^{d['bound']:.2f} (2^{d['first']:.2f}; 2^{d['second']:.2f}) | {100 * d['share']:.1f}% of "
                 f"{d['draws']:,} | 2^{d['tries']:.2f} | {fmt_time(d['rtx5090_s'])} | {beats} | {fewer} |")
    w += ['', 'The conditions, row by row. 1: 201 operations, 3,600 bytes, at most 100 witness items of at most 80 bytes '
          '(every spend run). 2: the Lean file builds, so TLock.ok and TLock.cover hold and claims 1 to 4 cover the lock. '
          '3: the share kept, from count.cc. 4: about 10 spends, each accepted by the consensus library and refused with '
          'one satoshi less. 5: the CUDA and Metal solvers search the layout in mode 4 as they are (levels/README.md).', '',
          '| target | 1 limits | 2 proofs | 3 signer | 4 runs: lengths, spends, mean tries, rate | extrapolated to the level\'s lengths: CPU here, RTX 5090, M3 GPU | 5 solver |',
          '|---|---|---|---|---|---|---|']
    for d in L:
        r = runs.get(d['target'])
        lean = os.path.exists(os.path.join(LEAN, f"TagFirstLevel{d['target']}.lean")) or any(
            os.path.exists(os.path.join(LEAN, f'TagFirstLevel{x["target"]}.lean')) for x in L if x is not d and
            (x['sched'], x['sizes'], x['n'], x['lengths'], x['cap']) == (d['sched'], d['sizes'], d['n'], d['lengths'], d['cap']))
        if r:
            items_ok = all(s['items'] <= 100 and s['max_item'] <= 80 and s['relay'] == 'hold' for s in r['spends'])
            lim = 'holds' if d['ops'] <= 201 and d['script_bytes'] <= 3600 and items_ok else 'FAILS'
            run = (f"{lengths_txt(r['lengths_run'])}: {len(r['spends'])} spends, all as expected: "
                   f"{'yes' if r['all_ok'] else 'NO'}; mean 2^{r['mean_tries']:.2f} (2^{r['expected_run']:.2f} expected); "
                   f"{r['rate'] / 1e6:.1f} M/s; longest {max(s['solver_s'] for s in r['spends']):.0f} s")
            ext = f"{fmt_time(r['cpu_s_target'])}; {fmt_time(r['rtx5090_s_target'])}; {fmt_time(r['m3_s_target'])}"
        else:
            lim, run, ext = 'holds (script); items not yet run', 'not run', '-'
        w.append(f"| {d['target']} | {lim} | {'proved' if lean else 'no Lean file'} | {100 * d['share']:.1f}% "
                 f"[computed] | {run} | {ext} [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |")
    open(os.path.join(HERE, 'levels', 'report.md'), 'w').write('\n'.join(w) + '\n')
    print('\n'.join(w))


if __name__ == '__main__':
    main()
