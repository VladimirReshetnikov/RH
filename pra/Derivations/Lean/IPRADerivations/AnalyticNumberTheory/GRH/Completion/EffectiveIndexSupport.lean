import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.SourceIndexProduct

/-!
# Object-level bounds for the slots of the source index product

`SourceIndexArithmetic.supportBit` is the primitive recursive support test of the source index
product: the level `N`, together with the primes `p < cutoff` with nonsplit character value,
`m ∤ p - 1`, `m ∤ p + 1`, odd order `r` of `-p` modulo `q` and `p ^ (r - 1) < m`.
`SourceIndexProduct.scanProduct` multiplies the factors `p ^ (supportBit p · exponent p)` over the
positions `p < len`, where the exponent is `E` at the level and `⌊U / p⌋` elsewhere.

This module derives, for arbitrary terms in an arbitrary context, what an upper bound for that
product needs from one slot:

* `factor_at_level`: at `p = N` the factor is `N ^ E`;
* `factor_beyond_cutoff`: at `p ≠ N` with `cutoff ≤ p` the factor is `1`;
* `factor_off_level_le`: at `p ≠ N` the factor is at most `B ^ ⌊U / p⌋` for every `B ≥ 1` with
  `p ≤ B`;
* `factor_at_zero_le_one`: at `p = 0 ≠ N` the factor is at most `1`.

The off-level part of the support test is restated as `exceptional`; `support_unfold` and
`scan_unfold` identify the existing programs with their explicit forms by reduction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexSupport

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open HeckeColengthLocalDegree (markedLocalDegree)
open SourceIndexArithmetic (supportBit factor factor_inside)
open SourceIndexProduct (exponent scanProduct)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The off-level part of the support test: `p` is prime, `p < cutoff`, the quadratic character
modulo `d` is `-1` at `p`, `m` divides neither `p - 1` nor `p + 1`, the order `r` of `-p` modulo
`q` is odd, and `p ^ (r - 1) < m`. Each condition is a bit and the test is their product. -/
def exceptional (p cutoff d q m : PTm k) : PTm k :=
  let r := markedLocalDegree p q
  eqb (ap1 primeCode p) one * eqb (monus (succ p) cutoff) zero * inst2 quadM p d *
    monus one (eqb (rem (monus p one) m) zero) * monus one (eqb (rem (succ p) m) zero) *
    eqb (rem r two) one * eqb (monus (succ (pw p (monus r one))) m) zero

/-- The support test is the level bit plus, away from the level, the off-level test. -/
theorem support_unfold (p N cutoff d q m : PTm k) :
    supportBit p N cutoff d q m = eqb p N + monus one (eqb p N) * exceptional p cutoff d q m := rfl

/-- The factor of the scan at the position `var 0`, reading the seven parameters from the nested
pair `var 1`. -/
def scanBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let z := sndT y
  factor (var 0) (fstT x) (sndT x) (fstT (fstT y)) (sndT (fstT y)) (fstT z)
    (exponent (var 0) (fstT x) (fstT (sndT z)) (sndT (sndT z)))

/-- The scan is the bounded product of `scanBody` over the packed parameters. -/
theorem scan_unfold (N cutoff d q m U E len : PTm k) :
    scanProduct N cutoff d q m U E len =
      ap2 (prodF scanBody) len (pairT (pairT N cutoff) (pairT (pairT d q) (pairT m (pairT U E)))) := rfl

/-- Substitution commutes with the scan. -/
theorem subst_scanProduct {j : ℕ} (σ : Fin k → PTm j) (N cutoff d q m U E len : PTm k) :
    Syn.subst σ (scanProduct N cutoff d q m U E len) =
      scanProduct (Syn.subst σ N) (Syn.subst σ cutoff) (Syn.subst σ d) (Syn.subst σ q)
        (Syn.subst σ m) (Syn.subst σ U) (Syn.subst σ E) (Syn.subst σ len) := by
  simp only [scan_unfold, subst_ap2, subst_pairT]

/-- The empty scan is one. -/
theorem scan_zero (N cutoff d q m U E : PTm k) :
    Γ ⊢[PRAAx] scanProduct N cutoff d q m U E zero ≐ one := by
  rw [scan_unfold]
  exact prod_zero _ _

private theorem mul_le_one {a b : PTm k} (ha : Γ ⊢[PRAAx] le a one) (hb : Γ ⊢[PRAAx] le b one) :
    Γ ⊢[PRAAx] le (a * b) one :=
  le_congr (.eqRefl _) (one_mul one) (Common.mul_le_mul ha hb)

/-- The off-level test is a bit. -/
theorem exceptional_le_one (p cutoff d q m : PTm k) :
    Γ ⊢[PRAAx] le (exceptional p cutoff d q m) one := by
  have quad : Γ ⊢[PRAAx] le (inst2 quadM p d) one :=
    le_trans (le_add_left _ _)
      (le_congr (qc_quad_split p d).eqSymm (.eqRefl _) (Common.eqb_le_one _ _))
  unfold exceptional
  exact mul_le_one (mul_le_one (mul_le_one (mul_le_one (mul_le_one (mul_le_one
    (Common.eqb_le_one _ _) (Common.eqb_le_one _ _)) quad) (Common.monus_le_self _ _))
    (Common.monus_le_self _ _)) (Common.eqb_le_one _ _)) (Common.eqb_le_one _ _)

/-- The off-level test fails at every position at or beyond the cutoff. -/
theorem exceptional_zero_of_cutoff_le {p cutoff : PTm k} (d q m : PTm k)
    (h : Γ ⊢[PRAAx] le cutoff p) : Γ ⊢[PRAAx] exceptional p cutoff d q m ≐ zero := by
  have strict : Γ ⊢[PRAAx] eqb (monus (succ p) cutoff) zero ≐ zero :=
    eqb_of_ne (.impI (not_succ_le_self p _
      (le_trans (Prf.hyp0 : (le (succ p) cutoff :: Γ) ⊢[PRAAx] le (succ p) cutoff) h.wk)))
  unfold exceptional
  exact mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left
    (mul_eq_zero_of_left (mul_eq_zero_of_right strict)))))

/-- At the level the support test succeeds. -/
theorem support_at_level {p N : PTm k} (cutoff d q m : PTm k) (h : Γ ⊢[PRAAx] eqb p N ≐ one) :
    Γ ⊢[PRAAx] supportBit p N cutoff d q m ≐ one := by
  rw [support_unfold]
  exact (congrAdd h (mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq (eq_of_eqb h)))).eqTrans
    (add_zero _)

/-- Away from the level the support test is the off-level test. -/
theorem support_off_level {p N : PTm k} (cutoff d q m : PTm k) (h : Γ ⊢[PRAAx] eqb p N ≐ zero) :
    Γ ⊢[PRAAx] supportBit p N cutoff d q m ≐ exceptional p cutoff d q m := by
  rw [support_unfold]
  have compl : Γ ⊢[PRAAx] monus one (eqb p N) ≐ one :=
    (congrMonus (.eqRefl one) h).eqTrans (monus_zero one)
  exact (congrAdd h ((congrMul compl (.eqRefl _)).eqTrans (one_mul _))).eqTrans (zero_add _)

/-- At the level the exponent is the level exponent. -/
theorem exponent_at_level {p N : PTm k} (U E : PTm k) (h : Γ ⊢[PRAAx] eqb p N ≐ one) :
    Γ ⊢[PRAAx] exponent p N U E ≐ E := by
  unfold exponent
  exact (congrAdd ((congrMul h (.eqRefl E)).eqTrans (one_mul E))
    (mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq (eq_of_eqb h)))).eqTrans (add_zero _)

/-- Away from the level the exponent is the natural quotient of the common numerator. -/
theorem exponent_off_level {p N : PTm k} (U E : PTm k) (h : Γ ⊢[PRAAx] eqb p N ≐ zero) :
    Γ ⊢[PRAAx] exponent p N U E ≐ quo U p := by
  unfold exponent
  have compl : Γ ⊢[PRAAx] monus one (eqb p N) ≐ one :=
    (congrMonus (.eqRefl one) h).eqTrans (monus_zero one)
  exact (congrAdd (mul_eq_zero_of_left h) ((congrMul compl (.eqRefl _)).eqTrans (one_mul _))).eqTrans
    (zero_add _)

/-- At the level the factor is the level raised to the level exponent. -/
theorem factor_at_level {p N : PTm k} (cutoff d q m U E : PTm k) (h : Γ ⊢[PRAAx] eqb p N ≐ one) :
    Γ ⊢[PRAAx] factor p N cutoff d q m (exponent p N U E) ≐ pw N E :=
  (factor_inside (support_at_level cutoff d q m h)).eqTrans
    (congrPw (eq_of_eqb h) (exponent_at_level U E h))

/-- Away from the level the factor is the position raised to the masked quotient. -/
theorem factor_off_level {p N : PTm k} (cutoff d q m U E : PTm k) (h : Γ ⊢[PRAAx] eqb p N ≐ zero) :
    Γ ⊢[PRAAx] factor p N cutoff d q m (exponent p N U E) ≐
      pw p (exceptional p cutoff d q m * quo U p) := by
  unfold factor
  exact congrPw (.eqRefl p) (congrMul (support_off_level cutoff d q m h) (exponent_off_level U E h))

/-- Away from the level, at or beyond the cutoff, the factor is one. -/
theorem factor_beyond_cutoff {p N cutoff : PTm k} (d q m U E : PTm k)
    (h : Γ ⊢[PRAAx] eqb p N ≐ zero) (hc : Γ ⊢[PRAAx] le cutoff p) :
    Γ ⊢[PRAAx] factor p N cutoff d q m (exponent p N U E) ≐ one :=
  (factor_off_level cutoff d q m U E h).eqTrans
    ((congrPw (.eqRefl p) (mul_eq_zero_of_left (exceptional_zero_of_cutoff_le d q m hc))).eqTrans
      (pw_zero p))

/-- Every power of zero is at most one. -/
theorem pw_zero_base_le_one (e : PTm k) : Γ ⊢[PRAAx] le (pw zero e) one := by
  refine .orE (zero_or_succ e) ?_ ?_
  · exact le_congr ((congrPw (.eqRefl zero) Prf.hyp0).eqTrans (pw_zero zero)).eqSymm (.eqRefl _)
      (le_refl one)
  · have h : ((e ≐ succ (pred e)) :: Γ) ⊢[PRAAx] pw zero e ≐ zero :=
      (congrPw (.eqRefl zero) Prf.hyp0).eqTrans ((pw_succ zero (pred e)).eqTrans (mul_zero _))
    exact le_congr h.eqSymm (.eqRefl _) (zero_le one)

/-- Away from the level, the factor at position zero is at most one. -/
theorem factor_at_zero_le_one {p N : PTm k} (cutoff d q m U E : PTm k)
    (h : Γ ⊢[PRAAx] eqb p N ≐ zero) (hp : Γ ⊢[PRAAx] p ≐ zero) :
    Γ ⊢[PRAAx] le (factor p N cutoff d q m (exponent p N U E)) one :=
  le_congr ((factor_off_level cutoff d q m U E h).eqTrans (congrPw hp (.eqRefl _))).eqSymm
    (.eqRefl _) (pw_zero_base_le_one _)

/-- Away from the level, the factor is at most `B ^ ⌊U / p⌋` for every positive bound `B` of the
position. -/
theorem factor_off_level_le {p N B : PTm k} (cutoff d q m U E : PTm k)
    (h : Γ ⊢[PRAAx] eqb p N ≐ zero) (hpB : Γ ⊢[PRAAx] le p B) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (factor p N cutoff d q m (exponent p N U E)) (pw B (quo U p)) := by
  refine .orE (zero_or_succ p) ?_ ?_
  · exact le_trans (factor_at_zero_le_one cutoff d q m U E h.wk Prf.hyp0) (pw_one_le hB.wk _)
  · have pos : ((p ≐ succ (pred p)) :: Γ) ⊢[PRAAx] le one p := Common.one_le_of_pos Prf.hyp0
    have small : ((p ≐ succ (pred p)) :: Γ) ⊢[PRAAx]
        le (exceptional p cutoff d q m * quo U p) (quo U p) :=
      le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right (quo U p) (exceptional_le_one p cutoff d q m))
    exact le_congr (factor_off_level cutoff d q m U E h.wk).eqSymm (.eqRefl _)
      (le_trans (pw_le_pw_exp pos small) (pw_le_pw _ hpB.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexSupport
