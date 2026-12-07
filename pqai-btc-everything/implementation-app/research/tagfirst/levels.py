"""Which levels of the candidate with tags over groups can be implemented: the table of the prompt of tagfirst-levels.

Reads the stage-3 lines of levels/screen.tsv (screen.py), keeps the best dozen layouts by head start and the best two
of each number of positions not among them, and for each target level picks, over those layouts, caps 1 to 6 and the
lengths below, the one with the fewest signer's tries whose whole bound is at least as strong as the target's.

    python3 levels.py [levels/screen.tsv[.gz]]      # writes levels/levels.md and levels/levels.json

Lengths: the first position at 53 to 58 bytes and the others at 59; and two positions below 59 (the first two, each
at 53 to 58). The bound: chain_party_tag_first's, first part A prod p_i and second part
sum_{l<h} (h)_(l+1) (prod_{j<l} p_j) b_l, with p and b of gate-proof/check/noclamp_bound.py, as tagfirst_bound.py
computes it [proved form; the numbers computed]. The share kept: draws of count.cc that leave 1 to A arrangements
[computed, simulated]. The signer's tries: 1 / ((N)_h prod p_exact(D_i) share), as p2wsh.Lock.owner_tries counts
them, times 1 / share [computed]. Times on an RTX 5090 and a MacBook M3's GPU [estimated] use the rates of
RATES, each a measured rate of the same solver mode (see levels/README.md)."""
import json, math, os, sys
from math import perm
HERE = os.path.dirname(os.path.abspath(__file__))
APP = os.path.join(HERE, '..', '..')
CHECK = os.path.join(APP, '..', '..', 'gate-proof', 'check')
sys.path[:0] = [HERE, APP, CHECK]
from ilock import events, script_of                       # noqa: E402
from qsb2 import predicate as pr                           # noqa: E402
from qsb2.script import count_ops                          # noqa: E402
from noclamp_bound import forced, others                   # noqa: E402
from chain_bound import product                            # noqa: E402


def lg(x):
    return math.log2(x) if x else float('-inf')

# The shipped levels of qsb2/p2wsh_pins.py: (name, bound in bits, signer's tries in bits)
SHIPPED = [(64, 64.09, 15.79), (72, 72.09, 23.79), (77, 77.42, 28.11), (79, 79.00, 29.79), (80, 80.09, 31.79),
           (85, 85.42, 36.11), (87, 87.00, 37.79), (88, 88.09, 39.79), (93, 93.42, 44.11), (95, 95.00, 45.79)]
TARGETS = [(f'{n}', b, t) for n, b, t in SHIPPED] + [('96', 96.0, None), ('100', 100.0, None), ('104', 104.0, None)]


def target_value(name, bits):
    """The bound a row must meet: for a shipped level its exact whole bound, PinLock.forgery_bound at the cutoff; for
    96, 100 and 104 a bound that rounds to at least that many bits at two decimals."""
    if int(name) in dict((n, 0) for n, _, _ in SHIPPED):
        from qsb2 import p2wsh_pins
        limits, n, k = p2wsh_pins.LEVELS[int(name)]
        lock = p2wsh_pins.PinLock.__new__(p2wsh_pins.PinLock)
        lock.D, lock.h, lock.n, lock.k = limits, len(limits), n, k
        lock.cutoff = math.factorial(len(limits) - k)
        return lock.forgery_bound()
    return 2 ** -(bits - 0.005)
# Tries a second. RTX 5090 and M3: the lock with pins, mode 4 of the same solver, measured at level 80's lengths
# (docs/pins.md: 3.83 billion over 2^35 tries; 51.6 million over two spends), times the ratio of the candidate's CPU
# rate to the lock with pins' CPU rate measured here (levels/README.md). 4.05 billion is the optimised CUDA build on the
# lock without pins, which the shipped table uses.
RATES = {'rtx5090': 3.83e9, 'm3': 51.6e6}
CAPS = range(1, 7)


def read(path):
    import gzip
    rows = {}
    for line in (gzip.open(path, 'rt') if path.endswith('.gz') else open(path)):
        tag, sched, sizes, h, k, n, draws, hist = line.rstrip('\n').split('\t')
        if tag != 's3': continue
        hist = dict((int(a), int(b)) for a, b in (x.split(':') for x in hist.split()))
        rows[(sched, sizes)] = dict(sched=sched, sizes=sizes, h=int(h), G=int(k), n=int(n), draws=int(draws), hist=hist)
    return list(rows.values())


def share(r, cap):
    return sum(r['hist'].get(a, 0) for a in range(1, cap + 1)) / r['draws']


def head(r, cap):
    s = share(r, cap)
    return lg(pr.ff(r['n'], r['h'])) + lg(s) - lg(cap) if s else None


def best_head(r):
    v = [(head(r, c), c) for c in CAPS if head(r, c) is not None]
    return max(v) if v else (-1, None)


def bound(lengths, A):
    h = len(lengths)
    p, b = [forced(c) for c in lengths], [others(c) for c in lengths]
    return A * product(p), sum(perm(h, l + 1) * product(p[:l]) * b[l] for l in range(h))


def tries(r, lengths, A):
    return 1 / (pr.ff(r['n'], r['h']) * math.prod(pr.p_exact(D) for D in lengths) * share(r, A))


def length_options(h):
    for a in range(53, 59): yield (a,) + (59,) * (h - 1)
    if h >= 2:
        for a in range(53, 59):
            for b in range(53, 59): yield (a, b) + (59,) * (h - 2)


def script_size(r, lengths):
    s = script_of([bytes(20)] * r['n'], bytes(33), lengths, r['sched'], r['sizes'])
    return len(s), count_ops(s)


def kept_layouts(rows):
    ranked = sorted(rows, key=lambda r: best_head(r)[0], reverse=True)
    out = ranked[:12]
    for h in range(7, 11):
        out += [r for r in ranked if r['h'] == h and r not in out][:2]
    return ranked, out


def pick(layouts, target):
    best = None
    for r in layouts:
        for A in CAPS:
            if not share(r, A): continue
            for L in length_options(r['h']):
                f, s = bound(L, A)
                if f + s > target: continue
                t = tries(r, L, A)
                if best is None or t < best[0]: best = (t, r, L, A, f, s)
    return best


def cpu_ratio(cpu, r, L):
    """The candidate's CPU rate at these lengths over the lock with pins' at level 80, both measured here by
    levels_run.py rate; 1 before they are measured."""
    if not cpu: return 1.0
    v = cpu.get(f"{r['sched']} {r['sizes']} {r['n']} {list(L)}")
    return v['rate'] / cpu['pins80']['rate'] if v else 1.0


def fmt_time(sec):
    if sec < 1: return 'under a second'
    for unit, k in (('s', 1), ('min', 60), ('hours', 3600), ('days', 86400)):
        if sec < 120 * k or unit == 'days':
            v = sec / k
            return f'{v:.0f} {unit}' if v >= 10 else f'{v:.1f} {unit}'


def lengths_txt(L):
    short = [x for x in L if x != 59]
    return ', '.join(map(str, short)) + f', {len(L) - len(short)} × 59'


def main():
    path = next((a for a in sys.argv[1:] if a.endswith(('.tsv', '.tsv.gz'))), None)
    if not path:
        path = os.path.join(HERE, 'levels', 'screen.tsv')
        if not os.path.exists(path): path += '.gz'
    
    rp = os.path.join(HERE, 'levels', 'cpu_ratio.json')
    cpu = json.load(open(rp)) if os.path.exists(rp) else None
    rows = read(path)
    ranked, layouts = kept_layouts(rows)
    out = {'dozen': [], 'levels': []}
    for r in ranked[:12] + [r for r in layouts if r not in ranked[:12]]:
        hs = {c: head(r, c) for c in CAPS}
        out['dozen'].append(dict(sched=r['sched'], sizes=r['sizes'], h=r['h'], G=r['G'], n=r['n'], draws=r['draws'],
                                 head={c: v for c, v in hs.items() if v is not None},
                                 share={c: share(r, c) for c in CAPS}, top12=r in ranked[:12]))
    for name, bits, shipped_tries in TARGETS:
        tv = target_value(name, bits)
        got = pick(layouts, tv)
        if not got: out['levels'].append(dict(target=name, none=True)); continue
        t, r, L, A, f, s = got
        size, ops = script_size(r, L)
        ratio = cpu_ratio(cpu, r, L)
        row = dict(target=name, target_bits=bits, target_exact=-lg(tv), sched=r['sched'], sizes=r['sizes'], h=r['h'], G=r['G'], n=r['n'],
                   lengths=list(L), cap=A, script_bytes=size, ops=ops, items=5 * r['h'] + r['G'] + 1,
                   first=lg(f), second=lg(s), bound=lg(f + s), share=share(r, A), draws=r['draws'], tries=lg(t),
                   cpu_ratio=ratio, rtx5090_s=t / (RATES['rtx5090'] * ratio), m3_s=t / (RATES['m3'] * ratio))
        if shipped_tries is not None:
            row['shipped'] = name; row['fewer'] = 2 ** (shipped_tries - lg(t))
        out['levels'].append(row)
    json.dump(out, open(os.path.join(HERE, 'levels', 'levels.json'), 'w'), indent=1)
    w = []
    w.append('| layout | schedule, joins | positions | groups | commitments | draws | head start at cap 1, 2, 3, 4, 5, 6 |')
    w.append('|---|---|---|---|---|---|---|')
    for i, d in enumerate(out['dozen']):
        hs = ', '.join(f"2^{d['head'][c]:.2f}" if c in d['head'] else '-' for c in CAPS)
        w.append(f"| {i + 1}{'' if d['top12'] else ' (best of its positions)'} | `{d['sched']} {d['sizes']}` | {d['h']} | "
                 f"{d['G']} | {d['n']} | {d['draws']:,} | {hs} |")
    w.append('')
    w.append('| target | schedule, joins | positions | commitments | lengths of T | cap | script | witness items | '
             'bound (first; second) | share kept | signer\'s tries | RTX 5090 | beats | fewer tries |')
    w.append('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|')
    for d in out['levels']:
        if d.get('none'): w.append(f"| {d['target']} | none | | | | | | | | | | | | |"); continue
        beat = f"{d['shipped']} (2^-{d['target_bits']:.2f}, ...)" if 'shipped' in d else '-'
        fewer = f"{d['fewer']:,.1f}×" if 'fewer' in d else '-'
        w.append(f"| {d['target']} | `{d['sched']} {d['sizes']}` | {d['h']} | {d['n']} | {lengths_txt(d['lengths'])} | "
                 f"{d['cap']} | {d['script_bytes']:,} bytes, {d['ops']} ops | {d['items']} | "
                 f"2^{d['bound']:.2f} (2^{d['first']:.2f}; 2^{d['second']:.2f}) | {100 * d['share']:.1f}% | "
                 f"2^{d['tries']:.2f} | {fmt_time(d['rtx5090_s'])} | {d['shipped'] if 'shipped' in d else '-'} | {fewer} |")
    open(os.path.join(HERE, 'levels', 'levels.md'), 'w').write('\n'.join(w) + '\n')
    print('\n'.join(w))


if __name__ == '__main__':
    main()
