import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithCompanion

/-! A quantifier-free intertwining condition for the two trace actions.
Use the matrix equality bit so induction on Hensel stages is available
inside iPRA. -/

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
def intertwines (X A Y N : PTm n) : Fm PTm n :=
  sameBit (rightMap X A N N N) (rightMap A Y N N N) N N ≐ one

ipra_subst intertwines [subst_sameBit,subst_rightMap]

theorem intertwine_id (h : Γ ⊢[PRAAx] canonicalCells X N N) :
    Γ ⊢[PRAAx] intertwines X (matId N) X N :=
  sameBit_of_same (chain (rightMap_id_right _ _ _ h) (flip (rightMap_id_left _ _ _ h)))

theorem intertwine_mul (a : Γ ⊢[PRAAx] intertwines X A Y N)
    (b : Γ ⊢[PRAAx] intertwines Y B Z N) :
    Γ ⊢[PRAAx] intertwines X (rightMap A B N N N) Z N :=
  sameBit_of_same (chain (flip (assoc X A B N N N N))
    (chain (post B N (same_of_sameBit a)) (chain (assoc A Y B N N N N)
      (chain (pre A N (same_of_sameBit b)) (flip (assoc A B Z N N N N))))))

theorem intertwine_scale (c : PTm n) (a : Γ ⊢[PRAAx] intertwines X A Y N) :
    Γ ⊢[PRAAx] intertwines X (matScale c A N N) Y N :=
  sameBit_of_same (chain (rightMap_scale_right c X A N N N)
    (chain (matScale_congr (.eqRefl _) (same_of_sameBit a))
      (flip (rightMap_scale_left c A Y N N N))))

theorem intertwine_sub (a : Γ ⊢[PRAAx] intertwines X A Y N)
    (b : Γ ⊢[PRAAx] intertwines X B Y N) :
    Γ ⊢[PRAAx] intertwines X (matSub A B N N) Y N :=
  sameBit_of_same (chain (rightMap_sub_right X A B N N N)
    (chain (matSub_congr (same_of_sameBit a) (same_of_sameBit b))
      (flip (rightMap_sub_left A B Y N N N))))

#print axioms intertwine_id
#print axioms intertwine_mul
#print axioms intertwine_scale
#print axioms intertwine_sub

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
