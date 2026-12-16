import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitActionMoves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarTranspose

/-! # Recover the action on a summand from its projection and section -/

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

theorem restrictAction_eq {P J A q r : PTm n}
    (pr : Γ ⊢[PRAAx] respectsRect A K P r q h)
    (sec : Γ ⊢[PRAAx] matEq (matMul P J r q r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (restrictAction K P J q r h) A r (r*h) :=
  matEq_trans (extend_intertwine J r pr)
    (matEq_trans (extend_congr A r h sec) (matEq_trans
      (matMul_congr_right A r (r*h) (r*h) (matKron_id r h)) (matMul_id_right A r (r*h))))

theorem headScalar_eq (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] matEq (headScalar K p b h) H p (p*h) :=
  restrictAction_eq (J := headIn p b) act.andE₁ (RationalBlockPartitions.top _ _ p (b+p) p)

theorem footScalar_eq (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] matEq (footScalar K p b h) F p (p*h) :=
  restrictAction_eq (J := footIn p b) act.andE₂.andE₂ (foot_project _ _ _ p b p)

theorem projected_restrictions
    (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] projectedAction K (headScalar K p b h) I (footScalar K p b h) p b h := by
  let q := p+(b+p)
  have same := matEq_refl (Γ := Γ) K q (q*h)
  exact .andI (respectsRect_change act.andE₁ (matEq_symm (headScalar_eq act)) same)
    (.andI act.andE₂.andE₁ (respectsRect_change act.andE₂.andE₂ (matEq_symm (footScalar_eq act)) same))

#print axioms restrictAction_eq
#print axioms projected_restrictions

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
