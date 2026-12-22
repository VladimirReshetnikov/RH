import IPRADerivations.Analysis.Exponential.RationalPowers.RootWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared

/-!
# Representation independence and decay of the root weights

The admissibility tests for exponents `a/b` and `c/d` agree if `a*d = c*b`
and both denominators are positive. Raising the two tests to powers `d`
and `b` yields the same integer inequality. Their actual dyadic weights
are consequently equal at every index and precision.

A lower bound `a/b ≥ 1/d` gives decay on the scale `n ≥ 2^(d*t)`.
For example, on the half-plane `a/b ≥ 1/2` one may take `d = 2`
regardless of the denominator used to present the exponent.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem raised_term (j n a b d : PTm k) :
    Γ ⊢[PRAAx] pw (pw j b * pw n a) d ≐ pw j (b * d) * pw n (a * d) :=
  (pw_mul_bases _ _ _).eqTrans (congrMul (pw_pow j b d) (pw_pow n a d))

private theorem raised_bound (K b d : PTm k) :
    Γ ⊢[PRAAx] pw (pw two (K * b)) d ≐ pw two ((K * b) * d) :=
  pw_pow _ _ _

private theorem root_test_transport (K j n : PTm k) {a b c d : PTm k}
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] a * d ≐ c * b)
    (test : Γ ⊢[PRAAx] le (pw j b * pw n a) (pw two (K * b))) :
    Γ ⊢[PRAAx] le (pw j d * pw n c) (pw two (K * d)) := by
  have terms : Γ ⊢[PRAAx] pw (pw j b * pw n a) d ≐ pw (pw j d * pw n c) b :=
    (raised_term j n a b d).eqTrans ((congrMul (congrAp2 powF (mul_comm b d) (.eqRefl j))
      (congrAp2 powF h (.eqRefl n))).eqTrans (raised_term j n c d b).eqSymm)
  have bounds : Γ ⊢[PRAAx] pw (pw two (K * b)) d ≐ pw (pw two (K * d)) b :=
    (raised_bound K b d).eqTrans ((congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (raised_bound K d b).eqSymm)
  have exp := Common.pos_of_one_le hb
  exact PowerCleared.pw_le_cancel (le_congr (terms.eqTrans (congrAp2 powF exp (.eqRefl _)))
    (bounds.eqTrans (congrAp2 powF exp (.eqRefl _))) (pw_le_pw d test))

/-- The cleared integer tests agree for equivalent positive-denominator fractions. -/
theorem rw_equivalent_tests (K j n : PTm k) {a b c d : PTm k}
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] a * d ≐ c * b) :
    Γ ⊢[PRAAx] (le (pw j b * pw n a) (pw two (K * b)) ⟶ le (pw j d * pw n c) (pw two (K * d))) ⋏
      (le (pw j d * pw n c) (pw two (K * d)) ⟶ le (pw j b * pw n a) (pw two (K * b))) :=
  .andI (.impI (root_test_transport K j n hb.wk h.wk Prf.hyp0))
    (.impI (root_test_transport K j n hd.wk h.eqSymm.wk Prf.hyp0))

/-- The actual weights depend only on the represented rational exponent. -/
theorem rw_equivalent_exponents (K n : PTm k) {a b c d : PTm k}
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] a * d ≐ c * b) :
    Γ ⊢[PRAAx] rootWeight K a b n ≐ rootWeight K c d n := by
  let w := rootWeight K c d n
  refine rw_unique K a b n (rw_le K c d n) (root_test_transport K w n hd h.eqSymm (rw_spec_le K c d n hd)) ?_
  refine .impI ?_
  have bad := rw_spec_gt (Γ := lt w (pw two K) :: Γ) K c d n Prf.hyp0
  refine .orE (lt_or_le (pw two (K * b)) (pw (succ w) b * pw n a)) Prf.hyp0 ?_
  exact le_lt_absurd _ (root_test_transport K (succ w) n hb.wk.wk h.wk.wk Prf.hyp0) bad.wk

/-- An integer comparison `S^b ≤ n^a` gives an upper bound on the scaled numerator. -/
theorem rw_weight_of_power (S K a b n : PTm k)
    (hb : Γ ⊢[PRAAx] le one b) (small : Γ ⊢[PRAAx] le (pw S b) (pw n a)) :
    Γ ⊢[PRAAx] le (S * rootWeight K a b n) (pw two K) := by
  let w := rootWeight K a b n
  have test : Γ ⊢[PRAAx] le (pw (S * w) b) (pw (pw two K) b) :=
    le_congr ((pw_mul_bases S w b).eqTrans (mul_comm _ _)).eqSymm (pw_pow two K b).eqSymm
      (le_trans (mul_le_mul_left (pw w b) small) (rw_spec_le K a b n hb))
  have bs := Common.pos_of_one_le hb
  exact PowerCleared.pw_le_cancel
    (le_congr (congrAp2 powF bs (.eqRefl _)) (congrAp2 powF bs (.eqRefl _)) test)

/-- For `a/b ≥ 1/d` and `n ≥ S^d`, the normalized weight is at most `1/S`. -/
theorem rw_decay_of_power (K a b n d S : PTm k) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (d * a)) (hS : Γ ⊢[PRAAx] le one S) (hn : Γ ⊢[PRAAx] le (pw S d) n) :
    Γ ⊢[PRAAx] le (S * rootWeight K a b n) (pw two K) :=
  rw_weight_of_power S K a b n hb
    (le_trans (pw_le_pw_exp hS hab) (le_congr (pw_pow S d a) (.eqRefl _) (pw_le_pw a hn)))

/-- The dyadic cutoff can use any `d` with `b ≤ d*a`. -/
theorem rw_relative_decay (K a b n d t : PTm k) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (d * a)) (hn : Γ ⊢[PRAAx] le (pw two (d * t)) n) :
    Γ ⊢[PRAAx] le (pw two t * rootWeight K a b n) (pw two K) :=
  rw_decay_of_power K a b n d (pw two t) hb hab (pw_one_le Common.one_le_two t)
    (le_congr ((pw_pow two t d).eqTrans (congrAp2 powF (mul_comm t d) (.eqRefl two))).eqSymm (.eqRefl _) hn)

/-- At `n ≥ 2^(b*t)`, the normalized root weight is at most `2^−t`. -/
theorem rw_dyadic_decay (K a b n t : PTm k) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le (pw two (b * t)) n) :
    Γ ⊢[PRAAx] le (pw two t * rootWeight K a b n) (pw two K) :=
  rw_relative_decay K a b n b t hb (le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b ha)) hn

#print axioms rw_dyadic_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
