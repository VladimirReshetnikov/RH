import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.Algebra.FiniteSeries.Tables
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Core.BoundedSums

/-! # Jets with scalar coefficients do not see the relation

`scalarImage q F N S` is the jet whose entry `i` is `S_i · e₀`, with `e₀ = basis q F 0`
and `S` a sequence of numbers. The term contains no relation. In every monic
packet `(q, F, R, S)` the unit is `e₀` (`MonicCoefficients.unit_basis`), so
`(a e₀)(b e₀) = (a b) e₀` (`mul_scaled_basis`). Hence the product of two such
jets in any packet is the image of the natural convolution of the two number
sequences (`jet_mul_image`): it is the same jet for every relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scalarImageBody : PTm 2 :=
  coeffScale (fstT (fstT (var 1))) (sndT (fstT (var 1))) (entry (sndT (var 1)) (var 0))
    (basis (fstT (fstT (var 1))) (sndT (fstT (var 1))) zero)

/-- The jet with entries `S_i · basis 0`. -/
def scalarImage (q F N S : PTm n) := sequence scalarImageBody N (pairT (pairT q F) S)
omit [Coefficients] in
ipra_subst scalarImage [subst_sequence]

theorem scalar_image_at (q F N S i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (scalarImage q F N S) i ≐ coeffScale q F (entry S i) (basis q F zero) :=
  (sequence_decode _ hi).eqTrans (by ipra_eval [scalarImageBody,subst_coeffScale,subst_basis,subst_entry])

/-- `S_i · T_(m−i)` for the data `((S, T), m)`. -/
def natCrossBody : PTm 2 :=
  entry (fstT (fstT (var 1))) (var 0) * entry (sndT (fstT (var 1))) (monus (sndT (var 1)) (var 0))

def natConvBody : PTm 2 := ap2 (sumF natCrossBody) (succ (var 0)) (pairT (var 1) (var 0))

/-- The natural convolution of two number sequences, at length `N`. -/
def scalarConv (N S T : PTm n) := sequence natConvBody N (pairT S T)
omit [Coefficients] in
ipra_subst scalarConv [subst_sequence]

omit [Coefficients] in
theorem nat_cross_at (S T m i : PTm n) :
    Γ ⊢[PRAAx] inst2 natCrossBody i (pairT (pairT S T) m) ≐ entry S i * entry T (monus m i) := by
  ipra_eval [natCrossBody,subst_entry]

omit [Coefficients] in
theorem scalar_conv_at (N S T m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (scalarConv N S T) m ≐ ap2 (sumF natCrossBody) (succ m) (pairT (pairT S T) m) :=
  (sequence_decode _ hm).eqTrans (by ipra_eval [natConvBody])

theorem scale_scalar_congr (q F A : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b A := by
  ipra_rw [h] using [subst_coeffScale]

section Monic
variable [MonicCoefficients]

/-- Scalar multiples of the unit multiply as scalars, in every packet. -/
theorem mul_scaled_basis (q F R S a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F a (basis q F zero)) (coeffScale q F b (basis q F zero)) ≐
      coeffScale q F (a * b) (basis q F zero) := by
  have pos := le_trans Common.one_le_two hq
  have ub := MonicCoefficients.unit_basis q F R S hq hF hR
  have e00 : Γ ⊢[PRAAx] coeffMul q F R S (basis q F zero) (basis q F zero) ≐ basis q F zero :=
    (mul_pair_congr _ _ _ _ ub.eqSymm ub.eqSymm).eqTrans ((unit_square q F R S hq hF hR).eqTrans ub)
  exact (coeff_scalar_left q F R S a _ _ pos).eqTrans ((scalar_right_congr q F a
    ((coeff_scalar_right q F R S b _ _ pos hF).eqTrans (scalar_right_congr q F b e00))).eqTrans
    (scale_mul q F a b _ pos))

theorem cauchy_image_step (q F R S N A B m K : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] lt m N) (hK : Γ ⊢[PRAAx] lt K (succ m))
    (ih : Γ ⊢[PRAAx] coeffSum (crossBody jetEntry jetEntry) q F K
        (crossData q F R S (scalarImage q F N A) (scalarImage q F N B) m) ≐
      coeffScale q F (ap2 (sumF natCrossBody) K (pairT (pairT A B) m)) (basis q F zero)) :
    Γ ⊢[PRAAx] coeffSum (crossBody jetEntry jetEntry) q F (succ K)
        (crossData q F R S (scalarImage q F N A) (scalarImage q F N B) m) ≐
      coeffScale q F (ap2 (sumF natCrossBody) (succ K) (pairT (pairT A B) m)) (basis q F zero) := by
  have pos := le_trans Common.one_le_two hq
  have Km := Common.le_of_lt_succ hK
  have hK1 : Γ ⊢[PRAAx] lt K N := lt_of_le_of_lt Km hm
  have hK2 : Γ ⊢[PRAAx] lt (monus m K) N := lt_of_le_of_lt (Common.monus_le_self m K) hm
  have summand := (cross_at _ _ _ _ _ _ _ _ _ K).eqTrans ((mul_pair_congr q F R S
    ((jet_entry _ _).eqTrans (scalar_image_at q F N A K hK1))
    ((jet_entry _ _).eqTrans (scalar_image_at q F N B _ hK2))).eqTrans (mul_scaled_basis q F R S _ _ hq hF hR))
  refine (coeff_sum_succ _ _ _ _ _).eqTrans ((sum_congr _ _ ih summand).eqTrans ?_)
  refine (scalar_add_vec q F _ _ _ pos).eqSymm.eqTrans (scale_scalar_congr q F _ ?_)
  exact (Prf.eqTrans (congrAdd (.eqRefl _) (nat_cross_at A B m K).eqSymm) (sum_succ' _ _ _).eqSymm)

theorem cauchy_image_partial (q F R S N A B m K : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] lt m N) (hK : Γ ⊢[PRAAx] le K (succ m))
    (base : Γ ⊢[PRAAx] coeffScale q F (ap2 (sumF natCrossBody) zero (pairT (pairT A B) m)) (basis q F zero) ≐
      coeffZero q F) :
    Γ ⊢[PRAAx] coeffSum (crossBody jetEntry jetEntry) q F K
        (crossData q F R S (scalarImage q F N A) (scalarImage q F N B) m) ≐
      coeffScale q F (ap2 (sumF natCrossBody) K (pairT (pairT A B) m)) (basis q F zero) := by
  have b0 := (coeff_sum_zero (Γ := Γ) (crossBody jetEntry jetEntry) q F
    (crossData q F R S (scalarImage q F N A) (scalarImage q F N B) m)).eqTrans base.eqSymm
  ipra_induct_upto K using [subst_coeffSum,subst_crossData,subst_scalarImage,subst_coeffScale,subst_basis]
  · exact b0
  · ipra_step [ih,less] with [b0,hq,hF,hR,hm,hK] using
      [subst_coeffSum,subst_crossData,subst_scalarImage,subst_coeffScale,subst_basis]
    exact cauchy_image_step _ _ _ _ _ _ _ _ (var 0) hq hF hR hm (lt_of_lt_of_le less hK) ih

end Monic

#print axioms scalar_image_at
#print axioms mul_scaled_basis
#print axioms cauchy_image_partial

end LeanProofs.IPRA.Algebra.FiniteSeries
