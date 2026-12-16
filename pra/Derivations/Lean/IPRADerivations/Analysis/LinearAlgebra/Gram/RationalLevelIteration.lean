import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDescent
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.EvalTactics

/-! # Bounded descent along iterates of the integral increment -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 10600

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U A M m X Y Z k T : PTm n}

private def nextColumn : PTm 3 :=
  let m := sndT (sndT (var 2))
  matMul (fstT (sndT (var 2))) (var 1) m m one

def columnIterate (A X m k : PTm n) :=
  ap2 (rec2 (fstT (var 0)) nextColumn) k (pairT X (pairT A m))

ipra_subst columnIterate

theorem iterate_start (A X m : PTm n) : Γ ⊢[PRAAx] columnIterate A X m zero ≐ X := by
  ipra_eval [columnIterate]

theorem iterate_step (A X m k : PTm n) :
    Γ ⊢[PRAAx] columnIterate A X m (succ k) ≐ matMul A (columnIterate A X m k) m m one := by
  ipra_eval [columnIterate,nextColumn,subst_matMul]

theorem descent_upto (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (hm : Γ ⊢[PRAAx] lt two M)
    (h : Γ ⊢[PRAAx] levelIsometry G U A M m) (ix : Γ ⊢[PRAAx] integerRect X m one)
    (bound : Γ ⊢[PRAAx] le (squaredLength G X m) T) (hk : Γ ⊢[PRAAx] le k T) :
    Γ ⊢[PRAAx] descent G A X m T k (columnIterate A X m k) := by
  ipra_binduct_upto k using [subst_descent,subst_columnIterate]
  · ipra_rw [iterate_start] using [subst_descent]
    exact .andI ix (.andI (le_congr (zero_add _).eqSymm (.eqRefl _) bound) (.impI .hyp0))
  · ipra_step [ih,lt] with [sg,pg,ig,hm,h,hk] using [subst_symmetric,subst_positivePivots,
      subst_integerMatrix,subst_levelIsometry]
    ipra_rw [iterate_step] using [subst_descent,subst_matMul,subst_columnIterate]
    exact descend sg pg ig hm h (lt_of_lt_of_le lt hk) ih

#print axioms descent_upto

end LeanProofs.IPRA.Analysis.RationalLatticeBox
