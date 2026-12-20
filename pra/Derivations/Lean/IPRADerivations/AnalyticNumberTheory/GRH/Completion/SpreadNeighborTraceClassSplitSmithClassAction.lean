import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassWeights

/-! Precompose an indexed map by an integral isometry and reindex
the resulting pair. Applying the inverse isometry recovers the index,
even though matrix codes are compared only on the active square. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (canonicalCells_of_integerCells)
open GaussianMatrixTransport (subst_transport subst_clearMap subst_divideMap)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width modulus)
open SpreadCodedTraceFamily (subst_unrealify0 subst_unrealify1 subst_codedRealify)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l t m X Y i : PTm n}

ipra_subst width [modulus,phi,pw,subst_ap2]
ipra_subst between [subst_transport,subst_width,subst_outbound,subst_inbound]
ipra_subst cleared [subst_clearMap,subst_between,subst_width]
ipra_subst mapWord [subst_packPair,subst_unrealify0,subst_unrealify1,subst_cleared,subst_halfRank]
ipra_subst mapIndex [rank,subst_mapWord,subst_arguments]
ipra_subst address [subst_mapIndex,subst_mapCount]
ipra_subst isoIndex [rank,subst_address,subst_inverseArgs]

ipra_subst recover [subst_transport,subst_width,subst_inbound,subst_outbound,subst_divideMap]
ipra_subst restorePair [subst_recover,subst_codedRealify,subst_halfRank]
ipra_subst candidate [subst_restorePair,subst_readA,subst_readB,subst_halfRank]
ipra_subst keptWord [sel,Foundations.BoundedReflection.wit,subst_volume,subst_halfRank,subst_arguments]
ipra_subst mapAt [subst_candidate,subst_keptWord]
ipra_subst isoWord [sel,Foundations.BoundedReflection.wit,subst_rectangle,subst_inverseArgs]
ipra_subst forward [subst_mapAt,quo,subst_isoWord,subst_mapCount]
ipra_subst backward [subst_mapAt,rem,subst_isoWord,subst_mapCount]

def move (s e t m p k q l X Y i : PTm n) :=
  let N := width s e
  isoIndex s e t m q l (rightMap X (forward s e p k q l i) N N N)
    (rightMap (backward s e p k q l i) Y N N N)

ipra_subst move [subst_isoIndex,subst_rightMap,subst_forward,subst_backward,subst_width]

theorem iso_flip (s e : PTm n) (h : Γ ⊢[PRAAx] isometry s e t m p k X Y) :
    Γ ⊢[PRAAx] isometry s e p k t m Y X :=
  .andI h.andE₂.andE₁ (.andI h.andE₁ (.andI h.andE₂.andE₂.andE₂ h.andE₂.andE₂.andE₁))

variable (s e : PTm n) (ht : Γ ⊢[PRAAx] prime t) (hm : Γ ⊢[PRAAx] le m (halfRank s e))
  (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include ht hm hp hk hq hl

theorem move_spec (h : Γ ⊢[PRAAx] isometry s e t m p k X Y)
    (g : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) :
    let j := move s e t m p k q l X Y i
    let N := width s e
    Γ ⊢[PRAAx] lt j (isoCount s e t m q l) ⋏
      same (forward s e t m q l j) (rightMap X (forward s e p k q l i) N N N) N N := by
  have a := iso_complete s e ht hm hq hl (iso_compose s e h (iso_sound s e hp hk hq hl g))
  exact .andI a.andE₁ a.andE₂.andE₁

theorem move_cancel (h : Γ ⊢[PRAAx] isometry s e t m p k X Y)
    (g : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) :
    let j := move s e t m p k q l X Y i
    Γ ⊢[PRAAx] move s e p k t m q l Y X j ≐ i := by
  let N := width s e
  let A := forward s e p k q l i
  have a := move_spec s e ht hm hp hk hq hl h g
  have b := move_spec s e hp hk ht hm hq hl (iso_flip s e h) a.andE₁
  have z := (iso_sound s e hp hk hq hl g).andE₁.andE₁
  exact iso_unique s e hp hk hq hl b.andE₁ g
    (chain b.andE₂ (chain (pre Y N a.andE₂) (chain (flip (assoc Y X A N N N N))
      (chain (post A N h.andE₂.andE₂.andE₂) (rightMap_id_left _ _ _ (canonicalCells_of_integerCells z))))))

#print axioms iso_flip
#print axioms move_spec
#print axioms move_cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
