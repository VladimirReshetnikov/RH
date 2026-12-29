import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCutDirectSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDirectPlacement

/-! # A common comparison built from the original actions

The tests use the original products on spaces of sizes r and s.
The cut is their direct sum. Neither the common metric nor auxiliary
placement maps need to be supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (upper lower)
open RationalCyclicAction (flip)
open RationalEqualizerTrace (cutSystem cutMark cutComparison inclLeft inclRight transport
  cutDepth_le cutSystem_direct_sum)
open RationalMetricTraceInequalities (scaledAdjoint selfAdjoint scaledAdjoint_direct_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a U V : PTm 2}
  {q p d f w H J r s x y Z B c G₁ A₁ T₁ S₁ e₁ G₂ A₂ T₂ S₂ e₂ δ : PTm n}

theorem direct_comparison
    (left : Γ ⊢[PRAAx] cutSystem G₁ A₁ T₁ S₁ e₁ c r)
    (right : Γ ⊢[PRAAx] cutSystem G₂ A₂ T₂ S₂ e₂ c s)
    (ad₁ : Γ ⊢[PRAAx] scaledAdjoint G₁ T₁ S₁ δ r)
    (ad₂ : Γ ⊢[PRAAx] scaledAdjoint G₂ T₂ S₂ δ s)
    (mh : Γ ⊢[PRAAx] cutMark A₁ T₁ S₁ H r) (mj : Γ ⊢[PRAAx] cutMark A₂ T₂ S₂ J s)
    (sh : Γ ⊢[PRAAx] selfAdjoint G₁ H r) (sj : Γ ⊢[PRAAx] selfAdjoint G₂ J s)
    (data : Γ ⊢[PRAAx] slotComparison a U V q p d f w H J r s x y Z B)
    (rows : let m := r+s
      Γ ⊢[PRAAx] slotProductRows U V q p d f Z A₁ T₁ A₂ T₂ r s x y (succ (((m*m)*(m*m))*two)) (m*m)) :
    let m := r+s
    Γ ⊢[PRAAx] cutComparison (blockDiagMat G₁ G₂ r s) (blockDiagMat A₁ A₂ r s)
      (blockDiagMat T₁ T₂ r s) (blockDiagMat S₁ S₂ r s) (blockDiagMat e₁ e₂ r s) c
      (transport (inclLeft r s) H (upper r s) m r) (transport (inclRight r s) J (lower r s) m s)
      m (succ (((m*m)*(m*m))*two)) := by
  ipra_obtain ⟨ih,ha,ht,_⟩ := mh
  ipra_obtain ⟨ij,ja,jt,_⟩ := mj
  exact comparison_of_summands (cutSystem_direct_sum left right) (scaledAdjoint_direct_sum ad₁ ad₂)
    (metricSummand_left _ _ _ _ _ _ _ _) (metricSummand_right _ _ _ _ _ _ _ _)
    left.andE₁ right.andE₁ (.andI ih sh) (.andI ij sj)
    (flip ha) (flip ht) (flip ja) (flip jt) data (cutDepth_le _ _) rows

#print axioms direct_comparison

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
