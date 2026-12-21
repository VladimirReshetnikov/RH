import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicDenominator

/-! # Measuring the discarded subspace by the orbit trace

The discarded projector is the orbit sum divided by the period.
Its rank can therefore be bounded without forming the section. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (subst_matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIndependentColumns (subst_idempotent complement selectedRank idempotent_trace)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open GaussianRationalSyntheticBounds (natCode subst_natCode)

open RationalMatrixTraceAndProjectors (matTrace_scale)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalLocalExceptional (scaleMat_add)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open GaussianRationalSyntheticBounds (natCode_multiply)
open RationalOrthogonalBasis (le_of_natCode_le)
open RationalMatrixTraceAndProjectors (matAdd_cancel_right)

theorem orbit_complement (A m i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] matEq (orbitSum A m i) (scaleMat (natCode i) (complement (cut A m i) m) m m) m m := by
  let C := cut A m i
  let R := complement C m
  let s := natCode i
  let B := scaleMat s C m m
  have eq := matEq_trans (matEq_symm (scaleMat_mul_left s (difference A m) (sectionMap A m i) m m m))
    (matMul_congr_right _ m m m (scale_section A m i hi))
  have x := matEq_trans (matAdd_comm (orbitSum A m i) B m m)
    (matEq_trans (matAdd_congr_matEq eq (matEq_refl _ _ _)) (prefix_identity A m i))
  have y := matEq_trans (matEq_symm (scaleMat_add (Γ := Γ) s R C m m))
    (RationalLocalInversion.scaleMat_congr_matEq (RationalDivision.rationalEq_refl _)
      (matAdd_sub_cancel (identityMat m) C m m))
  exact matAdd_cancel_right (matEq_trans x (matEq_symm y))

theorem orbit_trace (G A m i : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] le one i)
    (per : Γ ⊢[PRAAx] matEq (power A m i) (identityMat m) m m) :
    let r := selectedRank G (complement (cut A m i) m) m m
    Γ ⊢[PRAAx] matTrace (orbitSum A m i) m ≐ natCode (i*r) := by
  intro r
  have tr := idempotent_trace G _ m sym piv
    (RationalIndependentColumns.complement_idempotent (cut_idempotent A m i hi per))
  exact (matTrace_congr_matEq (orbit_complement A m i hi)).eqTrans
    ((matTrace_scale _ _ _).eqTrans ((multiply_congr (.eqRefl _) tr).eqTrans (natCode_multiply i r)))

theorem discarded (G A m i b : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] le one i)
    (per : Γ ⊢[PRAAx] matEq (power A m i) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] rationalLE (matTrace (orbitSum A m i) m) (natCode b)) :
    Γ ⊢[PRAAx] le (i * selectedRank G (complement (cut A m i) m) m m) b :=
  le_of_natCode_le (rationalLE_congr (orbit_trace G A m i sym piv hi per) (.eqRefl _) h)

#print axioms orbit_trace
#print axioms discarded

end LeanProofs.IPRA.Analysis.RationalCyclicAction
