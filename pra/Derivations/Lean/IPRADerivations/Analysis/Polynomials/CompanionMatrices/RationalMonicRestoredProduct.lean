import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDyadicProduct
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicNormValuation

/-! # Restoring the norm after dyadic scaling in a monic quotient

A fixed element multiplies a power of the identity and a product
of normalized factors. The scalars restore the original norm even
when either of the two remaining norms is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArithmetic (multiply)
open RationalDividedPowers (distributed power_rationalEq_congr scalar_one_power)
open RationalDivision (multiply_rationalEq_congr rationalEq_multiply_congr
  rationalEq_multiply_one_right rationalEq_of_eq rationalEq_refl rationalEq_trans)
open RationalDyadicRounding (scalar)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicPowerProduct (element product_eq)
open RationalMonicRepresentation (flat_norm_code)
open RationalMonicScalarNorm (norm)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)
open RationalScalarRows (rows shaped)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D m N x : PTm n} {f a b : PTm 2}

theorem identity_power (u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] power (norm F (rows (identityList m) m) m) u ≐ scalarOne := by
  have h := flat_norm_code F _ m hm hf (RationalMonicConstant.shape scalarOne m)
  have g := rationalEq_trans (rationalEq_of_eq h)
    (rationalEq_trans (RationalMonicConstant.scalar F m scalarOne hm hf)
      (rationalEq_of_eq (scalar_one_power m)))
  exact (power_rationalEq_congr u g).eqTrans (scalar_one_power u)

theorem restore_norm (u : PTm n) (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hs : Γ ⊢[PRAAx] shapes f m N x) (pos : Γ ⊢[PRAAx] positiveRatios a b N x) :
    let c := scalar a b
    let G := rows (identityList m) m
    let Z := rows (packed f c F m N x) m
    Γ ⊢[PRAAx] multiply (norm F (element F D G Z m u) m) (power (product c N x) m) ≐
      multiply (norm F D m) (norm F (fold f F m N x) m) := by
  intro c G Z
  have left := rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl (norm F D m))
    (rationalEq_of_eq (identity_power u hm hf))) (rationalEq_multiply_one_right _)
  have main := rationalEq_trans (product_eq F D G Z m u hm len hf hd (shaped _ _) (shaped _ _))
    (rationalEq_multiply_congr left (rationalEq_refl _))
  refine (multiply_rationalEq_congr main (rationalEq_refl _)).eqTrans ?_
  exact (multiply_associative _ _ _).eqTrans
    (multiply_rationalEq_congr (rationalEq_refl _) (dyadic_cancel hm len hf hs pos))

/-- An extra scalar stays outside the cancellation. -/
theorem restore_with {X Y C : PTm n} (K : PTm n)
    (h : Γ ⊢[PRAAx] multiply X (power C m) ≐ Y) :
    Γ ⊢[PRAAx] multiply X (power (multiply K C) m) ≐ multiply Y (power K m) := by
  have swap := (distributed K C m (Γ := Γ)).eqTrans (multiply_commutative _ _)
  exact (multiply_congr (.eqRefl _) swap).eqTrans
    ((multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr h (.eqRefl _)))

#print axioms identity_power
#print axioms restore_norm
#print axioms restore_with

end LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
