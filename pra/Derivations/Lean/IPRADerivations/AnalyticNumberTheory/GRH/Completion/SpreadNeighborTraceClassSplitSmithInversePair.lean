import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithInverseTest

/-! Inverses of integral lattice maps are unique on cells. This lets
the inverse witness participate in the search without changing the
multiplicity of the forward map. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (canonicalCells_of_integerCells)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc subst_same)
open SpreadCodedKroneckerDeterminant (integerCells)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y U V N : PTm n}

ipra_subst inversePair [subst_same,subst_rightMap,subst_matId]

theorem inverse_transport (x : Γ ⊢[PRAAx] same X U N N)
    (y : Γ ⊢[PRAAx] same Y V N N) (h : Γ ⊢[PRAAx] inversePair U V N) :
    Γ ⊢[PRAAx] inversePair X Y N :=
  .andI (chain (post Y N x) (chain (pre U N y) h.andE₁))
    (chain (post X N y) (chain (pre V N x) h.andE₂))

theorem inverse_unique (a : Γ ⊢[PRAAx] integerCells Y N) (b : Γ ⊢[PRAAx] integerCells V N)
    (h : Γ ⊢[PRAAx] inversePair X Y N) (g : Γ ⊢[PRAAx] inversePair U V N)
    (d : Γ ⊢[PRAAx] same X U N N) : Γ ⊢[PRAAx] same Y V N N := by
  have t := chain (post V N d) g.andE₁
  exact chain (flip (rightMap_id_right _ _ _ (canonicalCells_of_integerCells a))) (chain (pre Y N (flip t))
    (chain (flip (assoc Y X V N N N N)) (chain (post V N h.andE₂)
      (rightMap_id_left _ _ _ (canonicalCells_of_integerCells b)))))

private theorem cancel_middle (x : Γ ⊢[PRAAx] integerCells X N)
    (h : Γ ⊢[PRAAx] same (rightMap U V N N N) (matId N) N N)
    (g : Γ ⊢[PRAAx] same (rightMap X Y N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (rightMap (rightMap X U N N N) (rightMap V Y N N N) N N N)
      (matId N) N N := by
  have e := chain (assoc X U V N N N N) (chain (pre X N h)
    (rightMap_id_right _ _ _ (canonicalCells_of_integerCells x)))
  exact chain (flip (assoc (rightMap X U N N N) V Y N N N N)) (chain (post Y N e) g)

theorem inverse_compose (x : Γ ⊢[PRAAx] integerCells X N) (v : Γ ⊢[PRAAx] integerCells V N)
    (h : Γ ⊢[PRAAx] inversePair X Y N) (g : Γ ⊢[PRAAx] inversePair U V N) :
    Γ ⊢[PRAAx] inversePair (rightMap X U N N N) (rightMap V Y N N N) N :=
  .andI (cancel_middle x g.andE₁ h.andE₁) (cancel_middle v h.andE₂ g.andE₂)

#print axioms inverse_transport
#print axioms inverse_unique
#print axioms inverse_compose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
