import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithZeroBases

/-! Send each rank-zero isometry to the underlying tower by the
integral transitions at both ends. The five-symbol list recovers
its forward map, which in turn determines the isometry index. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (canonicalCells_of_integerCells)
open GaussianMatrixTransport (transport transport_mid transport_roundtrip subst_transport)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip subst_same)
open SpreadCodedKroneckerDeterminant (subst_kron)
open SpreadCodedTraceFamily (subst_unrealify0)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitWeak (width)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j X : PTm n}

ipra_subst unitCount [rank,subst_capacity,subst_halfRank,subst_residual]
ipra_subst unitWord [subst_pack,subst_unrealify0,subst_halfRank]
ipra_subst unitIndex [rank,subst_unitWord,subst_residual,subst_halfRank]
ipra_subst keptUnit [sel,Foundations.BoundedReflection.wit,subst_capacity,subst_residual,subst_halfRank]
ipra_subst doubled [subst_kron,subst_matId]
ipra_subst candidateUnit [subst_doubled,subst_grid,subst_halfRank]
ipra_subst unitAt [subst_candidateUnit,subst_keptUnit]

def zeroLabel (s e p q i : PTm n) :=
  unitIndex s e (between s e p zero q zero (forward s e p zero q zero i))

def zeroRead (s e p q j : PTm n) :=
  transport (inbound s e p zero) (unitAt s e j) (outbound s e q zero) (width s e)

ipra_subst zeroLabel [subst_unitIndex,subst_between,subst_forward]
ipra_subst zeroRead [subst_transport,subst_inbound,subst_unitAt,subst_outbound,subst_width]

theorem stabilizes_between (s e : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] maps s e p zero q zero X) :
    Γ ⊢[PRAAx] stabilizes s e (between s e p zero q zero X) :=
  .andI (integerCells_rightMap (zero_bases s e p).andE₁
    (integerCells_rightMap h.andE₁ (zero_bases s e q).andE₂))
    (.andI (between_first s e p zero hq (zero_le _) h.andE₂.andE₁)
      (between_second s e p zero hq (zero_le _) h.andE₂.andE₂))

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp hq

theorem zero_decode (hi : Γ ⊢[PRAAx] lt i (isoCount s e p zero q zero)) :
    let r := zeroLabel s e p q i
    let N := width s e
    Γ ⊢[PRAAx] lt r (unitCount s e) ⋏
      same (zeroRead s e p q r) (forward s e p zero q zero i) N N := by
  have a := le_trans (le_succ_self one) hp.andE₁
  have b := le_trans (le_succ_self one) hq.andE₁
  have f := (iso_sound s e hp (zero_le _) hq (zero_le _) hi).andE₁
  have t := unit_complete s e (stabilizes_between s e b f)
  exact .andI t.andE₁ (chain (transport_mid _ _ t.andE₂)
    (transport_roundtrip (inverse_transition s e a (zero_le _)).andE₂
      (inverse_transition s e b (zero_le _)).andE₂ (canonicalCells_of_integerCells f.andE₁)))

theorem zero_label_injective (hi : Γ ⊢[PRAAx] lt i (isoCount s e p zero q zero))
    (hj : Γ ⊢[PRAAx] lt j (isoCount s e p zero q zero))
    (d : Γ ⊢[PRAAx] zeroLabel s e p q i ≐ zeroLabel s e p q j) : Γ ⊢[PRAAx] i ≐ j := by
  have a := (zero_decode s e hp hq hi).andE₂
  have b := (zero_decode s e hp hq hj).andE₂
  ipra_rw [d] at a using [subst_same,subst_zeroRead]
  exact iso_unique s e hp (zero_le _) hq (zero_le _) hi hj (chain (flip a) b)

#print axioms stabilizes_between
#print axioms zero_decode
#print axioms zero_label_injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
