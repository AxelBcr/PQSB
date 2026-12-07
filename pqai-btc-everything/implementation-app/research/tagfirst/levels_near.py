"""The locks near each shipped level: for every level of the lock with pins, the lock of the candidate with tags over
groups that needs the fewest signer's tries among those whose whole bound is within half a bit of the shipped bound,
on either side. Same layouts, caps 1 to 6 and lengths as levels.py; same bound, share and tries [computed].

    python3 levels_near.py            # writes levels/near.json and levels/near.md (with runs/near-*.json if present)

A row whose lock is already a row of levels/levels.json (same schedule, joins, commitments, lengths and cap) says so
in `same_as`; it has its Lean file and spends there. The others get TagFirstNear*.lean (gate-proof/check/
tagfirst_instance.py --near) and spends (levels_run.py run NAME --near)."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import levels as lv                                       # noqa: E402
from levels import (read, kept_layouts, share, bound, tries, length_options, script_size, lg, fmt_time, lengths_txt,
                    SHIPPED, RATES, CAPS)                 # noqa: E402

WINDOW = 0.5


def key(d):
    return (d['sched'], d['sizes'], d['n'], tuple(d['lengths']), d['cap'])


def main():
    path = os.path.join(HERE, 'levels', 'screen.tsv')
    if not os.path.exists(path): path += '.gz'
    _, layouts = kept_layouts(read(path))
    rp = os.path.join(HERE, 'levels', 'cpu_ratio.json')
    cpu = json.load(open(rp))
    levels = {key(d): d['target'] for d in json.load(open(os.path.join(HERE, 'levels', 'levels.json')))['levels']}
    opts = []
    for r in layouts:
        for A in CAPS:
            if not share(r, A): continue
            for L in length_options(r['h']):
                f, s = bound(L, A)
                opts.append((tries(r, L, A), r, L, A, f, s))
    out = []
    for name, pin_bits, pin_tries in SHIPPED:
        near = [o for o in opts if abs(-lg(o[4] + o[5]) - pin_bits) <= WINDOW]
        t, r, L, A, f, s = min(near, key=lambda o: o[0])
        size, ops = script_size(r, L)
        v = cpu.get(f"{r['sched']} {r['sizes']} {r['n']} {list(L)}")
        ratio = v['rate'] / cpu['pins80']['rate'] if v else None
        d = dict(target=f'near{name}', shipped=name, pin_bits=pin_bits, pin_tries=pin_tries, sched=r['sched'],
                 sizes=r['sizes'], h=r['h'], G=r['G'], n=r['n'], lengths=list(L), cap=A, script_bytes=size, ops=ops,
                 items=5 * r['h'] + r['G'] + 1, first=lg(f), second=lg(s), bound=lg(f + s), share=share(r, A),
                 draws=r['draws'], tries=lg(t), cpu_ratio=ratio)
        d['off'] = -d['bound'] - pin_bits
        d['fewer'] = 2 ** (pin_tries - d['tries'])
        d['fewer_equal'] = 2 ** ((-d['bound'] - d['tries']) - (pin_bits - pin_tries))
        if ratio:
            d['rtx5090_s'] = t / (RATES['rtx5090'] * ratio); d['m3_s'] = t / (RATES['m3'] * ratio)
        if key(d) in levels: d['same_as'] = levels[key(d)]
        out.append(d)
    json.dump({'window': WINDOW, 'near': out}, open(os.path.join(HERE, 'levels', 'near.json'), 'w'), indent=1)

    lean = os.path.join(HERE, '..', '..', '..', '..', 'gate-proof', 'lean', 'GateProof')
    w = ['# The tag-first lock nearest each shipped level', '',
         f'For each level of the lock with pins (`docs/pins.md`), the lock of tags over groups with the fewest signer\'s '
         f'tries whose bound is within {WINDOW} bit of the shipped bound, either side (`levels_near.py`). "At equal '
         'strength" credits each bit of difference as a factor 2 of tries. Bounds: `chain_party_tag_first` at the cap, '
         'the proved form [computed numbers]; tries from the share of `count.cc` [computed, simulated]; GPU times from '
         'the estimated rates of `README.md` [estimated]; pins times are its shipped tries over the same rates.', '',
         '| shipped | pins tries | pins RTX 5090 / M3 | lock | lengths of T | cap | script | items | bound (vs pins) | '
         'share kept | tries | fewer | at equal strength | RTX 5090 / M3 | Lean | spends |',
         '|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|']
    for d in out:
        tgt = d.get('same_as')
        lf = f"TagFirstLevel{tgt}.lean" if tgt else f"TagFirstNear{d['shipped']}.lean"
        lean_ok = 'proved' if os.path.exists(os.path.join(lean, lf)) else 'no file'
        rp = os.path.join(HERE, 'runs', f"level-{tgt}.json" if tgt else f"{d['target']}.json")
        if os.path.exists(rp):
            rr = json.load(open(rp))
            run = (f"{len(rr['spends'])} at {lengths_txt(rr['lengths_run'])}, all as expected: "
                   f"{'yes' if rr['all_ok'] else 'NO'} ({'level ' + tgt if tgt else 'runs/' + d['target'] + '.md'})")
        else:
            run = 'not run'
        times = f"{fmt_time(d['rtx5090_s'])} / {fmt_time(d['m3_s'])}" if 'rtx5090_s' in d else '-'
        w.append(f"| {d['shipped']} (2^-{d['pin_bits']:.2f}) | 2^{d['pin_tries']:.2f} | "
                 f"{fmt_time(2 ** d['pin_tries'] / RATES['rtx5090'])} / {fmt_time(2 ** d['pin_tries'] / RATES['m3'])} | "
                 f"`{d['sched']} {d['sizes']}`, {d['n']} | {lengths_txt(d['lengths'])} | {d['cap']} | "
                 f"{d['script_bytes']:,} bytes, {d['ops']} ops | {d['items']} | 2^{d['bound']:.3f} ({d['off']:+.3f}) | "
                 f"{100 * d['share']:.1f}% of {d['draws']:,} | 2^{d['tries']:.2f} | {d['fewer']:.1f}× | "
                 f"{d['fewer_equal']:.1f}× | {times} | {lean_ok} ({lf}) | {run} |")
    open(os.path.join(HERE, 'levels', 'near.md'), 'w').write('\n'.join(w) + '\n')
    print('\n'.join(w))


if __name__ == '__main__':
    main()
