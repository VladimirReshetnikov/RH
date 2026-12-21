import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion

/-! # Natural multiples of rational matrices -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalNaturalScaling

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_represents)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_one scaleMat_at
  scaleMat_scaleMat)
open RationalDivision (rationalEq_of_eq reciprocal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalAlgebra (multiply_commutative multiply_add add_congr)
open RationalArithmetic (add)
open RationalPrimeValuation (nonzero nonzero_iff_of_representation)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)

theorem scale_zero (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode zero) A m k) (zeroMat m k) m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_scaleMat,subst_natCode,subst_zeroMat,subst_rationalEq,subst_cell]
  ipra_scope [i,j] sh Δ shifting [A,m,k]
  exact rationalEq_of_eq ((scaleMat_at _ A' m' k' i j hi hj).eqTrans
    ((RationalDivision.multiply_zero_left _).eqTrans (zeroMat_at m' k' i j hi hj).eqSymm))

theorem scalar_add (a b A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (scaleMat a A m k) (scaleMat b A m k) m k)
      (scaleMat (add a b) A m k) m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using
    [subst_scaleMat,subst_matAdd,RationalArithmetic.subst_add,subst_rationalEq,subst_cell]
  ipra_scope [i,j] sh Δ shifting [a,b,A,m,k]
  let x := cell A' i j
  apply rationalEq_of_eq
  refine (matAdd_at _ _ m' k' i j hi hj).eqTrans ?_
  refine (add_congr ((scaleMat_at a' _ _ _ i j hi hj).eqTrans (multiply_commutative a' x))
    ((scaleMat_at b' _ _ _ i j hi hj).eqTrans (multiply_commutative b' x))).eqTrans ?_
  exact (multiply_add x a' b').eqSymm.eqTrans ((multiply_commutative _ _).eqTrans
    (scaleMat_at _ _ _ _ i j hi hj).eqSymm)

theorem scale_succ (i A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (scaleMat (natCode i) A m k) A m k)
      (scaleMat (natCode (succ i)) A m k) m k := by
  ipra_rw [succ_eq_add_one i] using [subst_matEq,subst_scaleMat,subst_natCode]
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (scaleMat_one A m k))) ?_
  exact matEq_trans (scalar_add (natCode i) (natCode one) A m k)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_add i one)) (matEq_refl _ _ _))

theorem scale_two (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode two) A m k) (matAdd A A m k) m k :=
  matEq_trans (matEq_symm (scale_succ one A m k))
    (matAdd_congr_matEq (scaleMat_one A m k) (matEq_refl A m k))

theorem nat_nonzero (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] nonzero (natCode i) :=
  (nonzero_iff_of_representation (le_refl one) (natCode_represents i)).iffMpr
    (le_congr (.eqRefl _) (zabs_ofNat i).eqSymm hi)

theorem divide_scale (i A m k : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] matEq (scaleMat (reciprocal (natCode i)) (scaleMat (natCode i) A m k) m k) A m k :=
  matEq_trans (scaleMat_scaleMat _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq
      (RationalDivision.multiply_reciprocal_left _ (nat_nonzero i hi))) (matEq_refl _ _ _))
      (scaleMat_one A m k))

#print axioms scale_succ
#print axioms divide_scale

end LeanProofs.IPRA.Analysis.RationalNaturalScaling
