import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithIntertwine

/-! Duality for the two quadratic actions. Commutation with Ω implies
commutation with its conjugate 1 − Ω, and dualization reverses the
direction of the intertwiner. -/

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
open SpreadMatrixTrace (reverse_product star)
open SpreadOrthogonalProjector (adjoint)
open SpreadNeighborTraceForm (pull)

theorem intertwine_adjoint (h : Γ ⊢[PRAAx] intertwines X A Y N) :
    Γ ⊢[PRAAx] intertwines (adjoint Y N N) (adjoint A N N) (adjoint X N N) N :=
  sameBit_of_same (chain (flip (reverse_product A Y N N N))
    (chain (star (flip (same_of_sameBit h))) (reverse_product X A N N N)))

theorem commute_bar (b : Γ ⊢[PRAAx] same (matSub (matId N) X N N) Y N N)
    (a : Γ ⊢[PRAAx] canonicalCells A N N) (h : Γ ⊢[PRAAx] intertwines X A X N) :
    Γ ⊢[PRAAx] intertwines Y A Y N := by
  have e := chain (rightMap_id_left A N N a) (flip (rightMap_id_right A N N a))
  exact sameBit_of_same (chain (post A N (flip b)) (chain (rightMap_sub_left _ _ A N N N)
    (chain (matSub_congr e (same_of_sameBit h))
      (chain (flip (rightMap_sub_right A _ _ N N N)) (pre A N b)))))

theorem compatible_pull (b : Γ ⊢[PRAAx] same (matSub (matId N) X N N) Y N N)
    (g : Γ ⊢[PRAAx] intertwines (adjoint Y N N) G X N)
    (a : Γ ⊢[PRAAx] canonicalCells A N N) (h : Γ ⊢[PRAAx] intertwines X A X N) :
    Γ ⊢[PRAAx] intertwines (adjoint Y N N) (pull G A N) X N :=
  intertwine_mul (intertwine_adjoint (commute_bar b a h)) (intertwine_mul g h)

#print axioms intertwine_adjoint
#print axioms commute_bar
#print axioms compatible_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
