import PQSB.Params
import Introspection.PQSB.Sampling
import Mathlib.Tactic.Primality

/-! The secp256k1 group order `q` (`secpQ` of `pqsb-lean`, `curveOrder` here) and the
    coordinate-field prime `p = 2^256 - 2^32 - 977` (`secpP`) are prime.

    Both proofs are Lucas (Pratt) certificates checked by Mathlib's `primality` tactic: for each
    prime `n` of the certificate tree, a primitive root `a` with `a^((n-1)/2) = -1 mod n` (so
    `a^(n-1) = 1 mod n`) and `a^((n-1)/r) != 1 mod n` for every odd prime factor `r` of `n - 1`
    (`Mathlib.Tactic.Primality.prime_of_lucasCheck`, from `lucas_primality`), recursively
    down to `2^10`, below which `norm_num` checks primality. The modular powers and the
    factorizations of `n - 1` are evaluated by the kernel (`Eq.refl true` on
    `Mathlib.Tactic.Primality.lucasCheck`); nothing is run as compiled code, so the axioms are
    the standard three.

    The witnesses (smallest primitive roots, prime factors of each `n - 1`) were computed
    offline; a wrong witness makes the tactic fail, it cannot make a false statement pass.

    `fact_prime_secpQ` discharges the hypothesis `Fact (Nat.Prime secpQ)` of the curve model of
    `pqsb-lean` (`CurveData secpQ`). It says nothing about the other curve facts assumed there
    (the group of points, the generator, `xcoord`). -/
namespace Introspection.PQSB

/-- The two names of the secp256k1 group order agree. -/
theorem curveOrder_eq_secpQ : curveOrder = _root_.PQSB.secpQ := rfl

/-- **The secp256k1 group order is prime.** -/
theorem secp256k1_order_prime : Nat.Prime _root_.PQSB.secpQ := by
  unfold _root_.PQSB.secpQ
  primality (cert := .witnesses [
    -- 115792089237316195423570985008687907852837564279074904382605163141518161494337
    .lucas { root := 7, primeFactors := [2, 3, 149, 631, 107361793816595537, 174723607534414371449,
      341948486974166000522343609283189] },
    -- 107361793816595537
    .lucas { root := 3, primeFactors := [2, 16699, 85831, 4681609] },
    -- 174723607534414371449
    .lucas { root := 3, primeFactors := [2, 17, 59, 4051, 120233, 44706919] },
    -- 341948486974166000522343609283189
    .lucas { root := 2, primeFactors := [2, 3, 109, 29047611873442575647497758179] },
    -- 16699
    .lucas { root := 3, primeFactors := [2, 3, 11, 23] },
    -- 85831
    .lucas { root := 3, primeFactors := [2, 3, 5, 2861] },
    -- 4681609
    .lucas { root := 23, primeFactors := [2, 3, 97, 2011] },
    -- 4051
    .lucas { root := 10, primeFactors := [2, 3, 5] },
    -- 120233
    .lucas { root := 3, primeFactors := [2, 7, 19, 113] },
    -- 44706919
    .lucas { root := 6, primeFactors := [2, 3, 797, 9349] },
    -- 29047611873442575647497758179
    .lucas { root := 2, primeFactors := [2, 293, 305873, 545358713, 297159362677] },
    -- 2861
    .lucas { root := 2, primeFactors := [2, 5, 11, 13] },
    -- 2011
    .lucas { root := 3, primeFactors := [2, 3, 5, 67] },
    -- 9349
    .lucas { root := 2, primeFactors := [2, 3, 19, 41] },
    -- 305873
    .lucas { root := 3, primeFactors := [2, 7, 2731] },
    -- 545358713
    .lucas { root := 5, primeFactors := [2, 41, 59, 28181] },
    -- 297159362677
    .lucas { root := 2, primeFactors := [2, 3, 11, 461, 1627771] },
    -- 2731
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
    -- 28181
    .lucas { root := 2, primeFactors := [2, 5, 1409] },
    -- 1627771
    .lucas { root := 3, primeFactors := [2, 3, 5, 29, 1871] },
    -- 1409
    .lucas { root := 3, primeFactors := [2, 11] },
    -- 1871
    .lucas { root := 14, primeFactors := [2, 5, 11, 17] }])

/-- `curveOrder` (`ecc.N`) is prime. -/
theorem curveOrder_prime : Nat.Prime curveOrder := secp256k1_order_prime

/-- The secp256k1 group order is prime, as an instance for the curve model `PQSB.CurveData`. -/
instance fact_prime_secpQ : Fact (Nat.Prime _root_.PQSB.secpQ) := ⟨secp256k1_order_prime⟩

/-- **The secp256k1 coordinate-field prime `p = 2^256 - 2^32 - 977` is prime.** -/
theorem secp256k1_field_prime : Nat.Prime _root_.PQSB.secpP := by
  unfold _root_.PQSB.secpP
  primality (cert := .witnesses [
    -- 115792089237316195423570985008687907853269984665640564039457584007908834671663
    .lucas { root := 3, primeFactors := [2, 3, 7, 13441,
      205115282021455665897114700593932402728804164701536103180137503955397371] },
    -- 13441
    .lucas { root := 11, primeFactors := [2, 3, 5, 7] },
    -- 205115282021455665897114700593932402728804164701536103180137503955397371
    .lucas { root := 10, primeFactors := [2, 3, 5, 29, 31, 7723, 132896956044521568488119,
      255515944373312847190720520512484175977] },
    -- 7723
    .lucas { root := 3, primeFactors := [2, 3, 11, 13] },
    -- 132896956044521568488119
    .lucas { root := 6, primeFactors := [2, 3, 22149492674086928081353] },
    -- 255515944373312847190720520512484175977
    .lucas { root := 3, primeFactors := [2, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687,
      107590001] },
    -- 22149492674086928081353
    .lucas { root := 5, primeFactors := [2, 3, 5323, 173378833005251801] },
    -- 1627
    .lucas { root := 3, primeFactors := [2, 3, 271] },
    -- 2657
    .lucas { root := 3, primeFactors := [2, 83] },
    -- 4423
    .lucas { root := 3, primeFactors := [2, 3, 11, 67] },
    -- 41201
    .lucas { root := 3, primeFactors := [2, 5, 103] },
    -- 96557
    .lucas { root := 2, primeFactors := [2, 101, 239] },
    -- 7240687
    .lucas { root := 3, primeFactors := [2, 3, 1206781] },
    -- 107590001
    .lucas { root := 3, primeFactors := [2, 5, 7, 29, 53] },
    -- 5323
    .lucas { root := 5, primeFactors := [2, 3, 887] },
    -- 173378833005251801
    .lucas { root := 6, primeFactors := [2, 5, 2621, 24809, 13331831] },
    -- 1206781
    .lucas { root := 10, primeFactors := [2, 3, 5, 20113] },
    -- 2621
    .lucas { root := 2, primeFactors := [2, 5, 131] },
    -- 24809
    .lucas { root := 6, primeFactors := [2, 7, 443] },
    -- 13331831
    .lucas { root := 13, primeFactors := [2, 5, 971, 1373] },
    -- 20113
    .lucas { root := 10, primeFactors := [2, 3, 419] },
    -- 1373
    .lucas { root := 2, primeFactors := [2, 7] }])

end Introspection.PQSB
