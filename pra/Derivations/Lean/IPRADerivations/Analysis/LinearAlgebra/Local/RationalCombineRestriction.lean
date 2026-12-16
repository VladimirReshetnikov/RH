import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackInclusion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackRetract
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEmptyRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelPrefix

/-! # Extending a congruence kernel by a single test

Compute the new test in the old kernel coordinates. Compose the two
inclusions and their retractions, retaining the integral quotients. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalCongruenceStack

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matNeg)
open RationalIntegralBlocks (integerRect integer_mul subst_integerRect)
open RationalKernelProduct (levelRestriction subst_levelRestriction)
open RationalLevelPrefix (rows nextRow integer_rows)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M W S R U T B V p k q : PTm n}

def restriction (M W p k S R U : PTm n) :=
  levelRestriction M S p k (rows W k p) R U k ⋏ integerRect R k p

ipra_subst restriction [subst_levelRestriction,subst_integerRect,RationalLevelPrefix.subst_rows]

theorem append (iw : Γ ⊢[PRAAx] integerRect W q p) (hk : Γ ⊢[PRAAx] lt k q)
    (old : Γ ⊢[PRAAx] restriction M W p k S R U)
    (add : Γ ⊢[PRAAx] levelRestriction M T p one (matMul (nextRow W k p) S one p p) B V one)
    (ib : Γ ⊢[PRAAx] integerRect B one p) :
    Γ ⊢[PRAAx] restriction M W p (k+one) (matMul S T p p p) (stack R T B k p)
      (retract U V p (p+k)) := by
  unfold restriction levelRestriction at old
  unfold levelRestriction at add
  ipra_rcases old as ⟨⟨_,is,_,iu,eq,inv⟩,ir⟩
  ipra_rcases add as ⟨_,it,_,iv,eq',inv'⟩
  have e := add_assoc (Γ := Γ) p k one
  have ret := integer_retract iu iv
  ipra_rw [e] at ret using [subst_integerRect]
  have left := retract_eq inv inv'
  ipra_rw [e] at left using [subst_matEq,subst_matMul]
  refine .andI (.andI (le_refl _) (.andI (integer_mul is it) (.andI (integer_rows iw ?_)
    (.andI ret (.andI ?_ ?_))))) (integer_stack ir it ib)
  · exact le_congr (by ipra_ring) (.eqRefl _) hk
  · exact matEq_trans (matMul_congr_left _ _ _ _ (RationalLevelPrefix.split W k p))
      (stack_eq eq eq')
  · exact matEq_trans (matMul_congr_right _ _ _ _ (inclusion S R T B p k)) left

#print axioms append

end LeanProofs.IPRA.Analysis.RationalCongruenceStack
