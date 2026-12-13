import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithEquivariance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAdjunction

/-! An exact commuting composite BF suffices. Transport the action
across B, then use equivariance of the lift with this transported
action. No integrality hypothesis on B or its inverse is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadOrthogonalProjector (adjoint)
open SpreadNeighborTraceForm (pull compose)
open SpreadCodedTowerHenselSeed (henselLiftOfApprox henselSeedE henselSeedC)
variable {p m d r V : PTm n}

def conjugate (X B V N : PTm n) :=
  rightMap V (rightMap X B N N N) N N N

theorem conjugate_forward (X : PTm n)
    (b : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N) :
    Γ ⊢[PRAAx] intertwines X B (conjugate X B V N) N :=
  sameBit_of_same (flip (chain (flip (assoc B V (rightMap X B N N N) N N N N))
    (chain (post _ N b) (rightMap_id_left _ _ _ (rightMap_canonical _ _ _ _ _)))))

theorem conjugate_return (b : Γ ⊢[PRAAx] same (rightMap V B N N N) (matId N) N N)
    (h : Γ ⊢[PRAAx] intertwines X (rightMap B F N N N) X N) :
    Γ ⊢[PRAAx] intertwines (conjugate X B V N) F X N := by
  have e := chain (assoc X B F N N N N)
    (chain (same_of_sameBit h) (assoc B F X N N N N))
  exact sameBit_of_same (chain (assoc V _ F N N N N) (chain (pre V N e)
    (chain (flip (assoc V B _ N N N N))
      (chain (post _ _ b) (rightMap_id_left _ _ _ (rightMap_canonical _ _ _ _ _))))))

theorem orbit_lift (p d m r : PTm n)
    (hx : Γ ⊢[PRAAx] canonicalCells X N N)
    (bar : Γ ⊢[PRAAx] same (matSub (matId N) X N N) Y N N)
    (g : Γ ⊢[PRAAx] intertwines (adjoint Y N N) G X N)
    (a : Γ ⊢[PRAAx] intertwines X A (adjoint Y N N) N)
    (l : Γ ⊢[PRAAx] same (rightMap V B N N N) (matId N) N N)
    (b : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N)
    (h : Γ ⊢[PRAAx] intertwines X (rightMap B F N N N) X N) :
    let R := henselLiftOfApprox p d m A (pull G B N) G F N r
    Γ ⊢[PRAAx] intertwines X (rightMap B R N N N) X N := by
  have u := compatible_pull bar g (rightMap_canonical _ _ _ _ _) h
  have v := intertwine_same (flip (compose G B F N)) u
  have e : Γ ⊢[PRAAx] intertwines (adjoint Y N N)
      (henselSeedE p d m (pull G B N) G F N) X N :=
    intertwine_scale _ (intertwine_sub v g)
  have t := intertwine_hensel (henselSeedC p m) r hx a (conjugate_return l h) e
  exact intertwine_mul (conjugate_forward X b) t.andE₁

#print axioms conjugate_forward
#print axioms conjugate_return
#print axioms orbit_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
