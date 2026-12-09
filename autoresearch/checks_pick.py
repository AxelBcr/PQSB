"""Script assertions of the `pick` worker (loaded by josh_checks.py; `check` is injected).

Exact enumeration of the toy of Paper/introspection-lean/Introspection/Josh/UnionToy.lean and
PickToy.lean (claim A6.1: a signer-drawn nonce does not stop a searcher that picks among the
answers). The toy is written here from its definitions, not from the formulas of the Lean
statements:

* `m` challenges, `n` payloads (payload g passes the puzzle only at its own challenge g);
* a signing round at the challenge w returns payload w when w < n and nothing otherwise;
* the base signature has one component; the variants of a released payload g0 are the pairs whose
  selection is g0's, so a payload g' is a variant of g0 iff g' == g0 (UnionToy.base, mall);
* the oracle table gives each label (message, nonce) a uniform challenge; the signer draws `T`
  nonces uniformly, runs round j on (m0, nonce j), and the reply of Theorem 2 is the first round
  that returns a payload, while a searcher that picks may hand back any passing round.

Everything is an exact Fraction over the whole table and all nonce vectors, so a failure is a
counterexample to the statement the Lean file proves, and a pass is a check of its reading of the
model (the Lean theorems are the proofs).
"""
import itertools
from fractions import Fraction


def _toy(n):
    """The toy's functions, written from UnionToy.lean."""
    def search(w):
        return w if w < n else None

    def base_of(g):
        return (g,), ((),)  # (selections, signatures), one component

    def check_(w, g):
        return w == g

    def full(g):
        sel, sig = base_of(g)
        return {0: (sel[0], sig[0])}

    def in_mall(x, tau):
        return 0 in tau and tau[0][0] == x[0][0]  # exists s, tau 0 = some (x.1 0, s)

    def opens(g0, w):
        """Some payload passes the check at w, has a valid base signature (always) and is a variant of g0."""
        return any(check_(w, g) and in_mall(base_of(g), full(g0)) for g in range(n))

    return search, opens


def _runs_per_ws(n, m, nonces, rounds):
    """Every vector of round challenges (ws) with its exact weight, for the signer's rounds on the
    message m0: the table's cells at (m0, nonce) are independent uniform values, equal for equal nonces."""
    for rho in itertools.product(range(nonces), repeat=rounds):
        used = sorted(set(rho))
        for vals in itertools.product(range(m), repeat=len(used)):
            cell = dict(zip(used, vals))
            yield rho, tuple(cell[r] for r in rho), Fraction(1, nonces ** rounds * m ** len(used))


@check("pick.toy_per_run")
def _toy_per_run():
    n, m, nonces, rounds = 6, 9, 5, 3
    search, opens = _toy(n)
    alpha = Fraction(1, m)
    for g0 in range(n):
        assert all(opens(g0, w) == (w == g0) for w in range(m)), "opens(g0, w) iff w is g0's challenge"
        assert Fraction(sum(opens(g0, w) for w in range(m)), m) == alpha, "ForgerBound (1/m) is attained by each payload"
    assert Fraction(sum(any(opens(g0, w) for g0 in range(n)) for w in range(m)), m) == n * alpha, "union_tight"
    seen_replies = seen_gap = 0
    for rho, ws, _weight in _runs_per_ws(n, m, nonces, rounds):
        passing = [j for j in range(rounds) if search(ws[j]) is not None]
        pick = Fraction(sum(any(opens(search(ws[j]), w) for j in passing) for w in range(m)), m)
        assert pick == Fraction(len({ws[j] for j in passing}), m), "pick_eq: different challenges of the passing rounds over m"
        if passing:
            first = search(ws[passing[0]])  # the reply of Theorem 2
            honest = Fraction(sum(opens(first, w) for w in range(m)), m)
            assert honest == alpha, "opens_eq: the first passing round keeps the single-answer term alpha"
            assert pick <= len(passing) * alpha, "pick_le: at most N * alpha"
            assert pick <= rounds * alpha, "pick_le_rounds: at most T * alpha"
            seen_replies += 1
            if len({ws[j] for j in passing}) == len(passing):
                assert pick == len(passing) * alpha, "sign_vs_pick: exactly N * alpha when the answers differ"
                if len(passing) >= 2:
                    assert honest < pick, "sign_lt_pick"
                    seen_gap += 1
        else:
            assert pick == 0
    assert seen_replies > 0 and seen_gap > 0, "the enumeration reaches runs with a reply and with two different answers"


@check("pick.toy_typical")
def _toy_typical():
    n, m, nonces, rounds = 6, 9, 9, 3
    search, _opens = _toy(n)
    not_distinct = Fraction(0)
    pick_off = Fraction(0)
    for rho, ws, weight in _runs_per_ws(n, m, nonces, rounds):
        passing = [j for j in range(rounds) if search(ws[j]) is not None]
        distinct = len({ws[j] for j in passing}) == len(passing)
        not_distinct += weight * (not distinct)
        pick_off += weight * (Fraction(len({ws[j] for j in passing}), m) != Fraction(len(passing), m))
    pairs = rounds * (rounds - 1) // 2
    bound = pairs * (Fraction(1, nonces) + Fraction(1, m))
    assert not_distinct == pick_off, "pick_typical: the picker fails to get N * alpha exactly when two passing rounds share a challenge"
    assert 0 < not_distinct <= bound < 1, "distinct_answers_typical: T(T-1)/2 (1/|R| + 1/m) bounds the chance of a repeated challenge"
    same_nonce = Fraction(sum(1 for rho in itertools.product(range(nonces), repeat=rounds) if len(set(rho)) < rounds), nonces ** rounds)
    assert same_nonce <= pairs * Fraction(1, nonces), "nonces_collide"


@check("pick.toy_label_experiment")
def _toy_label_experiment():
    n, m, nonces, rounds = 3, 4, 3, 3  # a full table over two messages: m ** (2 * nonces) = 4096 tables
    search, opens = _toy(n)
    alpha = Fraction(1, m)
    other = 0  # the other message's nonce: its label (1, other) is a cell no round reads
    total = Fraction(1, m ** (2 * nonces) * nonces ** rounds)
    p_reply_open = p_reply = Fraction(0)
    p_q = {q: Fraction(0) for q in range(rounds + 1)}  # P[at most q rounds pass and a pick opens the other message]
    p_dist = {q: Fraction(0) for q in range(rounds + 1)}  # P[exactly q passing rounds, different challenges]
    p_dist_pick = {q: Fraction(0) for q in range(rounds + 1)}
    for table in itertools.product(range(m), repeat=2 * nonces):
        for rho in itertools.product(range(nonces), repeat=rounds):
            ws = [table[r] for r in rho]  # cells (m0, nonce), message 0
            w_other = table[nonces + other]  # cell (m1, other)
            passing = [j for j in range(rounds) if search(ws[j]) is not None]
            pick = any(opens(search(ws[j]), w_other) for j in passing)
            for q in range(len(passing), rounds + 1):
                p_q[q] += total * pick
            if passing:
                p_reply += total
                p_reply_open += total * opens(search(ws[passing[0]]), w_other)
            if len({ws[j] for j in passing}) == len(passing):
                p_dist[len(passing)] += total
                p_dist_pick[len(passing)] += total * pick
    assert p_reply_open <= alpha, "sign_label_le: at most alpha"
    assert p_reply_open == p_reply * alpha, "the toy attains it: alpha times the chance that the signer replies"
    for q in range(rounds + 1):
        assert p_q[q] <= q * alpha, "pick_label_le: at most q * alpha when at most q rounds pass"
        assert p_dist_pick[q] == p_dist[q] * q * alpha, "exactly q * alpha given q passing rounds with different challenges"
    assert p_dist[2] > 0 and p_dist_pick[2] > 0, "the case q = 2 is reached"
