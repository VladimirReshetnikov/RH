import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicReciprocal
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScaledFamily

/-! # A dyadically normalized product in a monic quotient

A rational upper bound A/B for each factor gives a rational scale
obtained by rounding upwards. After division the product has norm at
most one. The very same dyadic scales recover the original norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDyadicRounding (scalar subst_scalar reciprocal_bound scalar_nonzero)
open RationalGaussianEmbedding (embed scalarOne embed_one)
open RationalMonicAction (flat)
open RationalMonicRepresentation (flat_norm)
open RationalMonicScalarNorm (norm)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)
open RationalScalarRows (rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m N x : PTm n} {f a b : PTm 2}

/-- The polynomial one as a plain coefficient list. -/
def identityList (m : PTm n) := flat (RationalMonicConstant.constant scalarOne m) m

theorem identity_bound (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] bounded (embed (norm F (rows (identityList m) m) m)) (pw one m) (pw one m) := by
  refine bound_congr (flat_norm F _ m hm hf (RationalMonicConstant.shape scalarOne m)).eqSymm
    (.eqRefl _) (.eqRefl _) (norm_constant_bound _ _ _ _ _ hm hf (le_refl one) ?_)
  exact bound_congr embed_one.eqSymm (.eqRefl _) (.eqRefl _) GaussianRationalReciprocal.qone_bounded

def factorCaps (f a b : PTm 2) (F m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    bounded (embed (norm (Syn.shift F) (inst2 f (var 0) (Syn.shift x)) (Syn.shift m)))
      (pw (inst2 a (var 0) (Syn.shift x)) (Syn.shift m))
      (pw (inst2 b (var 0) (Syn.shift x)) (Syn.shift m)))

def positiveRatios (a b : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 a (var 0) (Syn.shift x)) ⋏ le one (inst2 b (var 0) (Syn.shift x)))

theorem dyadic_bound (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hs : Γ ⊢[PRAAx] shapes f m N x)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x) (caps : Γ ⊢[PRAAx] factorCaps f a b F m N x) :
    Γ ⊢[PRAAx] bounded (embed (norm F (rows (packed f (scalar a b) F m N x) m) m))
      (pw one m) (pw one m) := by
  refine bound_congr (.eqRefl _) (pw_base_one m).eqSymm (pw_base_one m).eqSymm
    (packed_bound hm len hf ?_)
  ipra_enter [hi] with [hm,len,hf] using [subst_length,subst_rowShape]
  have ab := pos.allOpen.wk.impE hi
  simp only [inst2,subst_scalar]
  exact scaled_norm_one hm len hf (hs.allOpen.wk.impE hi) ab.andE₁ ab.andE₂
    (caps.allOpen.wk.impE hi) (reciprocal_bound ab.andE₁ ab.andE₂)

theorem dyadic_cancel (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hs : Γ ⊢[PRAAx] shapes f m N x)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x) :
    let c := scalar a b
    Γ ⊢[PRAAx] rationalEq (multiply (norm F (rows (packed f c F m N x) m) m)
      (power (product c N x) m)) (norm F (fold f F m N x) m) := by
  dsimp only
  refine packed_cancel hm len hf hs ?_
  ipra_enter [hi]
  have ab := pos.allOpen.wk.impE hi
  simp only [inst2,subst_scalar]
  exact scalar_nonzero ab.andE₁ ab.andE₂

#print axioms identity_bound
#print axioms dyadic_bound
#print axioms dyadic_cancel

end LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
