import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClasses

/-! Separate the fixed frame data from the two varying Smith ranks.
The two chart factors specialize to exactly the transition matrices
used by the map counter. -/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank residual frame shear invRoot)
open SpreadNeighborSplitWeak (modulus)
open SpreadCodedAdaptedNeighbor (adaptedSplitBasis adaptedSplitBasisInv
  subst_adaptedSplitBasis subst_adaptedSplitBasisInv)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank eqK)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l : PTm n}

def frameX (s e p : PTm n) :=
  frame (shear p (modulus s e)) (invRoot p (modulus s e))
def frameY (s e p : PTm n) :=
  SpreadNeighborSplitChart.back (shear p (modulus s e)) (invRoot p (modulus s e))

theorem input_eq (s e p k : PTm n) :
    adaptedSplitBasisInv
      (unchart (frameY s e p) (towerBases s e).H (towerBases s e).K (halfRank s e) k)
      p k (two * halfRank s e) = inbound s e p k := by
  unfold inbound towerBack inverse frameY adaptedSplitBasisInv halfRank SpreadNeighborSplitWeak.width
  rfl

theorem output_eq (s e p k : PTm n) :
    adaptedSplitBasis
      (chart (frameX s e p) (towerBases s e).L (towerBases s e).R (halfRank s e) k)
      p k (two * halfRank s e) = outbound s e p k := by
  unfold outbound towerChart program frameX adaptedSplitBasis halfRank SpreadNeighborSplitWeak.width
  rfl

def rankArgs (p W C X Y L R H K k l : PTm n) :=
  pairT (pairT (pairT p p) (pairT W C))
    (pairT (adaptedSplitBasisInv (unchart Y H K W k) p k (two*W))
      (adaptedSplitBasis (chart X L R W l) p l (two*W)))

def rankCount (p W C X Y L R H K k l : PTm n) :=
  let a := rankArgs p W C X Y L R H K k l
  let b := rankArgs p W C X Y L R H K l k
  let size := volume (p*p) W
  let c := rank (eqK pairTest accepted) size a
  let d := rank (eqK pairTest accepted) size b
  rank (eqK inverseTest both) (c*d) (pairT (pairT (p*p) (pairT (p*p) W)) (pairT a b))

ipra_subst rankArgs [subst_adaptedSplitBasisInv,subst_adaptedSplitBasis,subst_chart,subst_unchart]
ipra_subst rankCount [rank,subst_volume,subst_rankArgs]

theorem rank_args_eq (s e p k l : PTm n) :
    rankArgs p (halfRank s e) (residual s e) (frameX s e p) (frameY s e p)
      (towerBases s e).L (towerBases s e).R (towerBases s e).H (towerBases s e).K k l =
      arguments s e p k p l := by
  unfold rankArgs arguments
  rw [input_eq,output_eq]

theorem rank_count_eq (s e p k l : PTm n) :
    rankCount p (halfRank s e) (residual s e) (frameX s e p) (frameY s e p)
      (towerBases s e).L (towerBases s e).R (towerBases s e).H (towerBases s e).K k l =
      isoCount s e p k p l := by
  simp only [rankCount,rank_args_eq,isoCount,rectangle,inverseArgs,mapCount]

#print axioms input_eq
#print axioms output_eq
#print axioms rank_args_eq
#print axioms rank_count_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
