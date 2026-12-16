import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarRestriction

/-! # Build the scalar action from its three summands -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalKroneckerProduct (matKron_id)
namespace OrbitMap

variable {K H I F p b h : PTm n}

def splitScalars (H I F p b h : PTm n) :=
  let q := p+(b+p)
  stack (extend H (headOut p b) p p q h) (extend I (midOut p b) b b q h)
    (extend F (footOut p b) p p q h) p b (q*h)

ipra_subst splitScalars [subst_stack,subst_extend,subst_headOut,subst_midOut,subst_footOut]

theorem projected_split (H I F p b h : PTm n) :
    Γ ⊢[PRAAx] projectedAction (splitScalars H I F p b h) H I F p b h := by
  let q := p+(b+p)
  exact .andI (RationalBlockPartitions.top _ _ p (b+p) (q*h))
    (.andI (mid_project _ _ _ p b (q*h)) (foot_project _ _ _ p b (q*h)))

theorem bodyScalar_eq (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] matEq (bodyScalar K p b h) I b (b*h) :=
  restrictAction_eq (J := bodyIn p b) act.andE₂.andE₁ (mid_project _ _ _ p b b)

theorem projected_body (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] projectedAction K H (bodyScalar K p b h) F p b h := by
  let q := p+(b+p)
  have eq := matEq_symm (bodyScalar_eq act)
  exact .andI act.andE₁ (.andI
    (respectsRect_change act.andE₂.andE₁ eq (matEq_refl K q (q*h))) act.andE₂.andE₂)

#print axioms projected_split
#print axioms bodyScalar_eq
#print axioms projected_body

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
