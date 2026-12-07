"""Condition 4 of the prompt of tagfirst-levels: spends of a level's layout with the CPU solver, at the shortest lengths
where a spend takes about 30 seconds or less here, then extrapolated to the level's own lengths.

    python3 levels_run.py rate                    # the CPU rates of the lock with pins (level 80) and of each row's layout
    python3 levels_run.py run TARGET [RUNS]       # RUNS spends (10) of the row of levels/levels.json for TARGET
    python3 levels_run.py rate --near             # the CPU rates of the layouts of levels/near.json not yet measured
    python3 levels_run.py run NAME --near         # spends of the row NAME (near77, ...) of levels/near.json

Each spend is one lock from a public label ('tagfirst-levels run TARGET K', as gate-proof/check/tagfirst_levels.py
draws a test lock from its label: a test lock, never funded), the search of qsb2.solver on the CPU build, the hits
filtered in Python by irun.ILock (solve_tags, count_forge, the cap), then the witness; accepted by Bitcoin Core's
consensus library, refused with one satoshi less, the arrangements left at most the cap, and the relay rules of
model.p2wsh_relay_rules. As irun.py real does, with the lengths of any position and locks from a label. Writes
runs/level-TARGET.json and .md: the lengths run, each spend's tries and seconds, the rate, and the extrapolation."""
import hashlib, json, math, os, random, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
APP = os.path.join(HERE, '..', '..')
CHECK = os.path.join(APP, '..', '..', 'gate-proof', 'check')
sys.path[:0] = [HERE, APP, CHECK]
import tagfirst_levels as T                              # noqa: E402
(ilock, isolve, irun), NOTE = T.modules()
from qsb2 import solver, model, predicate as pr, p2wsh, p2wsh_pins   # noqa: E402
from levels import RATES                                  # noqa: E402
BUDGET_S = 30
BINARY = next(b for b in (os.path.join(APP, 'solver', n) for n in ('search_shani_cpu', 'search_cpu')) if os.path.exists(b))
NEAR = '--near' in sys.argv
LEVELS = os.path.join(HERE, 'levels', 'near.json' if NEAR else 'levels.json')
RUNS = os.path.join(HERE, 'runs')


def label_scalars(label, limits, n):
    """Scalars and key drawn from a public label, as tagfirst_levels.test_lock draws them."""
    N = p2wsh.N
    rng = random.Random(hashlib.sha256(label.encode()).digest())
    L = pr.bounds(max(limits))[1]
    lo, hi = L + 1, (N - 1) // 2 - L
    width = (hi - lo + 1) // n
    spread = width - 2 * L - 1
    cells = list(range(n)); rng.shuffle(cells)
    return [lo + c * width + rng.randrange(spread) for c in cells], 1 + rng.randrange(N - 1)


def ilock_of(row, limits, label):
    s, key = label_scalars(f"{label} {row['sched']} {row['sizes']} {list(limits)} {row['n']} {row['cap']}", limits, row['n'])
    return irun.ILock(s, key, tuple(limits), row['sched'], row['sizes'], row['cap'])


def expected(row, limits):
    return 1 / (pr.ff(row['n'], row['h']) * math.prod(pr.p_exact(D) for D in limits) * row['share'])


def rows():
    if NEAR: return {d['target']: d for d in json.load(open(LEVELS))['near'] if not d.get('same_as')}
    return {d['target']: d for d in json.load(open(LEVELS))['levels'] if not d.get('none')}


def out_name(target):
    return target if NEAR else f'level-{target}'


def rate_cmd():
    if NEAR: return rate_missing()
    out = {}
    s, key = label_scalars('tagfirst-levels rate pins 80', p2wsh_pins.LEVELS[80][0], 79)
    pins = p2wsh_pins.PinLock(s, key, p2wsh_pins.LEVELS[80][0], 4)
    t, sec = solver.rate(pins, BINARY, seconds=20)
    out['pins80'] = dict(tries=t, seconds=sec, rate=t / sec)
    print(f'lock with pins, level 80: {t:,} tries in {sec:.1f} s, {t / sec / 1e6:.1f} million a second', flush=True)
    for name, row in rows().items():
        key_ = f"{row['sched']} {row['sizes']} {row['n']} {row['lengths']}"
        if key_ in out: continue
        lk = ilock_of(row, row['lengths'], 'tagfirst-levels rate')
        t, sec = solver.rate(lk, BINARY, seconds=20)
        out[key_] = dict(tries=t, seconds=sec, rate=t / sec)
        print(f'{key_}: {t:,} tries in {sec:.1f} s, {t / sec / 1e6:.1f} million a second', flush=True)
    out['binary'] = os.path.basename(BINARY); out['threads'] = os.cpu_count()
    for k, v in out.items():
        if isinstance(v, dict) and k != 'pins80': print(f"{k}: {v['rate'] / out['pins80']['rate']:.3f} of the lock with pins'")
    json.dump(out, open(os.path.join(HERE, 'levels', 'cpu_ratio.json'), 'w'), indent=1)


def rate_missing():
    """As rate_cmd for the layouts of levels/near.json that cpu_ratio.json does not have; the others are kept."""
    path = os.path.join(HERE, 'levels', 'cpu_ratio.json')
    out = json.load(open(path))
    for name, row in rows().items():
        key_ = f"{row['sched']} {row['sizes']} {row['n']} {row['lengths']}"
        if key_ in out: continue
        lk = ilock_of(row, row['lengths'], 'tagfirst-levels rate')
        t, sec = solver.rate(lk, BINARY, seconds=20)
        out[key_] = dict(tries=t, seconds=sec, rate=t / sec)
        print(f"{key_}: {t:,} tries in {sec:.1f} s, {t / sec / 1e6:.1f} million a second, "
              f"{t / sec / out['pins80']['rate']:.3f} of the lock with pins'", flush=True)
    json.dump(out, open(path, 'w'), indent=1)


def run_lengths(row, cpu_rate):
    """The target's lengths with the first position longer, until the expected tries take BUDGET_S at cpu_rate."""
    L = list(row['lengths'])
    while expected(row, L) / cpu_rate > BUDGET_S and L[0] < 59: L[0] += 1
    return L


def run_cmd(target, runs):
    row = rows()[target]
    ratio = json.load(open(os.path.join(HERE, 'levels', 'cpu_ratio.json')))
    cpu = ratio[f"{row['sched']} {row['sizes']} {row['n']} {row['lengths']}"]['rate']
    L = run_lengths(row, cpu)
    exp = expected(row, L)
    print(f"{'' if NEAR else 'level '}{target}: {row['sched']} {row['sizes']}, {row['n']} commitments, cap {row['cap']}; run at {L} "
          f"(target {row['lengths']}); expected 2^{math.log2(exp):.2f} tries, about {exp / cpu:.0f} s here", flush=True)
    spends = []
    for k in range(runs):
        lock = ilock_of(row, L, f'tagfirst-levels run {target} {k}')
        tx = irun.new_tx(); t0 = time.time()
        sol, tries, secs = solver.search(lock, tx, irun.AMOUNT, BINARY)
        wall = time.time() - t0
        wit = lock.witness(tx, irun.AMOUNT, sol)
        bad = irun.new_tx(98_999); bad.locktime = tx.locktime; bad.inputs[0].sequence = tx.inputs[0].sequence
        acc = irun.library(lock.script, tx, wit); less = irun.library(lock.script, bad, wit)
        relay = model.p2wsh_relay_rules(wit)
        raw, vb = irun.vsize(tx, wit)
        ok = acc and not less and lock.left <= row['cap'] and not relay
        s = dict(k=k, tries=tries, solver_s=round(secs, 3), wall_s=round(wall, 2), left=lock.left, library=acc,
                 one_less=less, relay=relay or 'hold', items=len(wit) - 1, max_item=max(len(x) for x in wit[:-1]),
                 script=len(wit[-1]), raw=raw, vsize=vb, ok=ok)
        spends.append(s)
        print(f"  {tries:,} tries, 2^{math.log2(tries):.2f}, {secs:.1f} s in the solver; arrangements left {lock.left}; "
              f"library {acc}, one satoshi less {less}; relay {relay or 'hold'}; {len(wit) - 1} items, {vb:,} vB; "
              f"as expected: {ok}", flush=True)
    tt, ts = sum(s['tries'] for s in spends), sum(s['solver_s'] for s in spends)
    clock = 'in the solver'
    if ts < 1:                     # searches too short for the solver's clock: the wall time, which includes Python
        ts, clock = sum(s['wall_s'] for s in spends), 'of wall time (the searches were too short for the solver\'s clock)'
    r = tt / ts
    target_tries = 2 ** row['tries']
    vb_target = math.ceil((4 * spends[0]['vsize'] - sum(a - b for a, b in zip(L, row['lengths']))) / 4)
    out = dict(target=target, sched=row['sched'], sizes=row['sizes'], n=row['n'], cap=row['cap'], lengths_run=L,
               lengths_target=row['lengths'], expected_run=math.log2(exp), spends=spends, total_tries=tt,
               total_s=ts, clock=clock, rate=r, mean_tries=math.log2(tt / len(spends)), all_ok=all(s['ok'] for s in spends),
               target_tries=row['tries'], cpu_s_target=target_tries / r,
               cpu_ratio=row['cpu_ratio'], rtx5090_s_target=target_tries / (RATES['rtx5090'] * row['cpu_ratio']),
               m3_s_target=target_tries / (RATES['m3'] * row['cpu_ratio']), vsize_target=vb_target,
               binary=os.path.basename(BINARY), threads=os.cpu_count(), builder=NOTE)
    os.makedirs(RUNS, exist_ok=True)
    json.dump(out, open(os.path.join(RUNS, f'{out_name(target)}.json'), 'w'), indent=1)
    md = [f"# {'Near ' + str(row['shipped']) if NEAR else 'Level ' + target}: `{row['sched']} {row['sizes']}`, {row['n']} commitments, cap {row['cap']}", '',
          f"Run at lengths {L}; the level's lengths are {row['lengths']}. CPU solver `{out['binary']}`, "
          f"{out['threads']} threads. Test locks from the public labels 'tagfirst-levels run {target} K': never funded.", '',
          '| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |',
          '|---|---|---|---|---|---|---|---|---|']
    for s in spends:
        md.append(f"| {s['k']} | {s['tries']:,}, 2^{math.log2(s['tries']):.2f} | {s['solver_s']:.1f} s | {s['left']} | "
                  f"{'accepted' if s['library'] else 'REFUSED'} | {'refused' if not s['one_less'] else 'ACCEPTED'} | "
                  f"{s['relay']} | {s['items']} | {s['vsize']:,} |")
    md += ['', f"**[measured]** {len(spends)} spends, {tt:,} tries in {ts:.1f} s {clock}: {r / 1e6:.1f} million tries "
               f"a second. Mean tries 2^{out['mean_tries']:.2f} against 2^{out['expected_run']:.2f} expected at these "
               f"lengths [computed]. All as expected: {'yes' if out['all_ok'] else 'NO'}.", '',
           f"**[extrapolated]** At the level's lengths, 2^{row['tries']:.2f} expected tries [computed]: "
           f"{out['cpu_s_target']:,.0f} s on this CPU at the measured rate; on an RTX 5090 "
           f"{out['rtx5090_s_target']:,.1f} s and on a MacBook M3's GPU {out['m3_s_target']:,.0f} s at the "
           f"estimated rates [estimated] of levels/README.md. Size at the level's lengths: about {vb_target:,} vB "
           f"[computed from these spends]."]
    open(os.path.join(RUNS, f'{out_name(target)}.md'), 'w').write('\n'.join(md) + '\n')


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if a != '--near']
    if args[0] == 'rate': rate_cmd()
    else: run_cmd(args[1], int(args[2]) if len(args) > 2 else 10)
