import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftEstimate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftKernel

/-! # Integral coordinates for the two parts of a lift

Cut the input at any column. The image and discriminant remain
unchanged. The lift now has the two integral blocks needed for
the level condition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockMatrices (subMat)
open RationalBlockTriangular (zeroMat)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (head)
open RationalLevelColumns (lifts)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H E R A a b d m k T δ : PTm n}

theorem chart_estimate (dim : Γ ⊢[PRAAx] d ≐ m+k)
    (cap : Γ ⊢[PRAAx] indexCondition (sectionDet R a d) E T) :
    let V := head R a d
    let X := subMat V zero zero m b
    let Z := subMat V m zero k b
    let F := liftImage A R a b d
    let I := sectionDet R a d
    let D := disc H F b b
    (Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      matEq (matMul (ratInv F b) F b b b) (identityMat b) b b ⋏ nonzero I ⋏ indexEquation I D E δ) →
    (Γ ⊢[PRAAx] matEq (matMul (ratInv F b) F b b b) (identityMat b) b b ⋏
      integerRect X m b ⋏ integerRect Z k b ⋏
      lifts (subMat R zero zero a m) (subMat R zero m a k)
        (subMat A zero zero b m) (subMat A zero m b k) F X Z a b m k b ⋏
      le (pw T two * magnitude D) (pw δ two * denominatorOf D)) := by
  intro V X Z F I D data
  ipra_rcases data as ⟨iv,ker,inv,ni,eq⟩
  have hr := matEq_hcat_subMat (Γ := Γ) R a m k
  have ha := matEq_hcat_subMat (Γ := Γ) A b m k
  ipra_rw [← dim] at hr using [subst_matEq]
  ipra_rw [← dim] at ha using [subst_matEq]
  ipra_rcases split_lift iv dim ker (matEq_refl F b b) hr ha as ⟨ix,iz,src⟩
  exact .andI inv (.andI ix (.andI iz (.andI src (lift_estimate ni eq cap))))

#print axioms chart_estimate

end LeanProofs.IPRA.Analysis.RationalMetricGraph
