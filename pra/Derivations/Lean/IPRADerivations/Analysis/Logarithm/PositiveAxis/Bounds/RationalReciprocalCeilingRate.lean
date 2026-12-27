import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmEquality
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Dividing by a reciprocal exponential ceiling

Inverting the normalized lower fraction recovers the upper fraction
exactly. Its logarithmic bound pays one numerator unit at the original
ceiling scale, even when the target scale is different. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalDivision

open RationalArithmetic (multiply multiply_guard)
open RationalGaussianEmbedding (scalarOne)
open RationalNormalForm (normalize_idempotent normalize_well_formed)

theorem reciprocal_fraction {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] reciprocal (normalize (ZT.ofNat a) b) ≐ normalize (ZT.ofNat b) a := by
  have prod : Γ ⊢[PRAAx] multiply (normalize (ZT.ofNat b) a) (normalize (ZT.ofNat a) b) ≐
      scalarOne :=
    RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
      (normalize_well_formed _ _ (le_refl one))
      (RationalRepresentations.represents_multiply _ _ _ _ _ _
        (normalize_preserves_value (ZT.ofNat b) a ha) (normalize_preserves_value (ZT.ofNat a) b hb))
      (normalize_preserves_value (ZT.ofNat one) one (le_refl one))
      (Common.one_le_mul _ _ ha hb) (le_refl one) (by ipra_lc)
  exact (reciprocal_of_mul_eq_one prod).eqTrans (normalize_idempotent _ _ ha)

#print axioms reciprocal_fraction

end RationalDivision

namespace RationalLogarithmRate

open RationalDivision (divide rationalEq_of_eq reciprocal_fraction)

theorem under_divide_ceiling {X T A D : PTm n} {σ price c : ZT n}
    (hT : Γ ⊢[PRAAx] le one T) (hA : Γ ⊢[PRAAx] le one A) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf X)) (denominatorOf X) T σ)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat D*(ZT.ofNat A*σ + ZT.ofNat T*(price+ZT.ofNat one)))
      (ZT.ofNat (T*A)*c)) :
    let z := divide X (normalize (ZT.ofNat (bottom A price)) (top A price))
    Γ ⊢[PRAAx] under (zabs (numeratorOf z)) (denominatorOf z) D c := by
  have cap := paid A price hA
  have inv := reciprocal_fraction cap.andE₁.andE₂ cap.andE₁.andE₁
  have hy := under_rationalEq (rationalEq_of_eq inv) (under_normalize cap)
  have h := Common.one_le_mul _ _ hT hA
  have left := change_scale (b := ZT.ofNat A*σ) hT h hx (by ipra_ring)
  have right := change_scale (b := ZT.ofNat T*(price+ZT.ofNat one)) hA h hy (by ipra_ring)
  exact under_scaled h hD (under_multiply h left right) (by ipra_zle zsl fit)

#print axioms under_divide_ceiling

end RationalLogarithmRate

end LeanProofs.IPRA.Analysis
