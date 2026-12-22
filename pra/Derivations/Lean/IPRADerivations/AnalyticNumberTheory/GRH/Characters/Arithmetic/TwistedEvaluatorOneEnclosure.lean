import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistedEvaluatorOne

/-!
# Changing cutoff and precision in the compiled principal twist

Write `q = dQ`. At the fixed cutoff both signs occur equally often.
At `r` extra bits, the refinement error costs at most
`(1 − 2^(−r))/(128q)` and the later tail costs at most `1/(128q)`.
This gives a uniform radius `1/(64q)` and a lower bound `22/(64q)`
on the signed value of every later, finer table.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open AbsDiff (absd)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The principal evaluation reads a window starting at the first positive argument. -/
private theorem twisted_window {d Q : PTm k} (N K : PTm k)
    (hd : Γ ⊢[PRAAx] le one d) (hQ : Γ ⊢[PRAAx] le one Q) :
    let U := twistedOneTable N d Q K
    let W (χ : PTm 2) := dyadicWindow χ (d * Q) (quadTwistPar d Q) one N K one one
    Γ ⊢[PRAAx] (U.pos ≐ W quadTwistP) ⋏ (U.neg ≐ W quadTwistM) := by
  let y := oneWeightParam K
  let x := pairT Q (pairT y (pairT d d))
  have start (f : PTm 2) : Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF (offB f)) N (pairT zero x) :=
    (congrAp2 (sumF f) (zero_add N).eqSymm (.eqRefl x)).eqTrans
      ((sum_split f zero N x).eqTrans ((congrAdd (sum_zero f x) (.eqRefl _)).eqTrans (zero_add _)))
  have p := ttl_ser_tail_sum rwG quadP quadTwistP hd hQ
    (fun i z d' _ h => tw_series_twistP rwG i z d' h) (fun i _ _ hd' hQ' => ttl_twistP_rem hd' hQ' i) N zero y
  have m := ttl_ser_tail_sum rwG quadM quadTwistM hd hQ
    (fun i z d' _ h => tw_series_twistM rwG i z d' h) (fun i _ _ hd' hQ' => ttl_twistM_rem hd' hQ' i) N zero y
  exact .andI
    ((tw_eval_principal_pos rwG (N := N) (d := d) (y := y) hQ).eqTrans
      ((start (tabMassB (twWB rwG quadP))).eqTrans p))
    ((tw_eval_principal_neg rwG (N := N) (d := d) (y := y) hQ).eqTrans
      ((start (tabMassB (twWB rwG quadM))).eqTrans m))

/-- Increasing precision alone costs at most `(1 − 2^(−r))/(128q)`. -/
theorem twisted_one_table_precision {d Q : PTm k} (r : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    let q := d * Q
    let N := realOneCutoff q
    let K := realOnePrecision q
    let S := pw two r
    let U := twistedOneTable N d Q K
    let V := twistedOneTable N d Q (K + r)
    Γ ⊢[PRAAx] le (num 128 * q * absd (V.pos + S * U.neg) (V.neg + S * U.pos)) (pred S * pw two K) := by
  intro q N K S U V
  have hq := rcc_one_le_mod (rcc_prime_one_le hd) hQ (.eqRefl q)
  have hm := twist_mean hd ho hQ hc
  have mass := real_char_count_bound quadTwistP quadTwistM (twist_bound hd hQ) hm
  have cut : Γ ⊢[PRAAx] N ≐ q * (num 64 * q) := by
    dsimp only [N, realOneCutoff]
    ipra_ring
  have low := twisted_window N K (rcc_prime_one_le hd) hQ
  have high := twisted_window N (K + r) (rcc_prime_one_le hd) hQ
  have e := AbsDiff.absd_congr (congrAdd high.andE₁ (congrMul (.eqRefl S) low.andE₂))
    (congrAdd high.andE₂ (congrMul (.eqRefl S) low.andE₁))
  exact le_congr (congrMul (by ipra_ring) e.eqSymm) (.eqRefl _)
    (dyadic_block_precision quadTwistP quadTwistM one r one (Common.pos_of_one_le hq)
      (le_refl one) hm mass cut (real_one_precision q hq))

/-- At `r` extra bits, the combined radius is `(2 − 2^(−r))/(128q)`. -/
theorem twisted_one_later_table_enclosure_count {d Q M : PTm k} (r : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hM : Γ ⊢[PRAAx] le (realOneCutoff (d * Q)) M) :
    let q := d * Q
    let K := realOnePrecision q
    let S := pw two r
    let U := twistedOneTable (realOneCutoff q) d Q K
    let V := twistedOneTable M d Q (K + r)
    Γ ⊢[PRAAx] le (num 128 * q * absd (V.pos + S * U.neg) (V.neg + S * U.pos) + pw two K) (two * pw two (K + r)) := by
  intro q K S U V
  exact dyadic_join_errors (K := K) (r := r)
    (twisted_one_table_tail_count (K + r) hd ho hQ hc hM) (twisted_one_table_precision r hd ho hQ hc)

/-- A single radius `1/(64q)` works at every cutoff and precision above the fixed ones. -/
theorem twisted_one_later_table_enclosure_unit {d Q M : PTm k} (r : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hM : Γ ⊢[PRAAx] le (realOneCutoff (d * Q)) M) :
    let q := d * Q
    let K := realOnePrecision q
    let S := pw two r
    let U := twistedOneTable (realOneCutoff q) d Q K
    let V := twistedOneTable M d Q (K + r)
    Γ ⊢[PRAAx] le (num 64 * q * absd (V.pos + S * U.neg) (V.neg + S * U.pos)) (pw two (K + r)) := by
  dsimp only
  refine Common.mul_cancel_le Common.one_le_two ?_
  ipra_le sl (twisted_one_later_table_enclosure_count r hd ho hQ hc hM) + 𝔞 (pw two (realOnePrecision (d * Q)))

/-- The original enclosure of radius `4/(64q)`. -/
theorem twisted_one_later_table_enclosure {d Q M : PTm k} (r : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hM : Γ ⊢[PRAAx] le (realOneCutoff (d * Q)) M) :
    let q := d * Q
    let K := realOnePrecision q
    let S := pw two r
    let U := twistedOneTable (realOneCutoff q) d Q K
    let V := twistedOneTable M d Q (K + r)
    Γ ⊢[PRAAx] le (num 64 * q * absd (V.pos + S * U.neg) (V.neg + S * U.pos)) (num 4 * pw two (K + r)) := by
  intro q K S U V
  exact le_trans (twisted_one_later_table_enclosure_unit r hd ho hQ hc hM) (by ipra_le 3 * 𝔞 (pw two (K + r)))

/-- Every later, finer observation has signed value at least `22/(64q)`. -/
theorem twisted_one_later_table_margin {d Q M : PTm k} (r : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hM : Γ ⊢[PRAAx] le (realOneCutoff (d * Q)) M) :
    let q := d * Q
    let K := realOnePrecision q
    let V := twistedOneTable M d Q (K + r)
    Γ ⊢[PRAAx] le (num 22 * pw two (K + r) + num 64 * q * V.neg) (num 64 * q * V.pos) := by
  intro q K V
  let S := pw two r
  let U := twistedOneTable (realOneCutoff q) d Q K
  have fixed : Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * q * U.neg) (num 64 * q * U.pos) :=
    twisted_one_table_margin hd ho hQ hc
  have dist : Γ ⊢[PRAAx] le (num 64 * q * absd (V.pos + S * U.neg) (V.neg + S * U.pos)) (pw two (K + r)) :=
    twisted_one_later_table_enclosure_unit r hd ho hQ hc hM
  have side := AbsDiff.le_absd_r (Γ := Γ) (V.pos + S * U.neg) (V.neg + S * U.pos)
  have scale : Γ ⊢[PRAAx] pw two (K + r) ≐ S * pw two K := (pw_add two K r).eqTrans (mul_comm _ _)
  ipra_le 𝔞 S * sl fixed + 64 * 𝔞 q * sl side + sl dist with 23 * natEq scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
