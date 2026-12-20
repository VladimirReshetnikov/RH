import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassIndicator

/-! At rank zero the split diagonal is the identity, so both
transition matrices are integral. The zero ranks in any two lists
therefore supply a common class, with an explicit isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells_congr_same canonicalCells_of_integerCells)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit diagSplit_at splitDiagVal_tail
  splitDiagEntry_eq splitDiagEntry_ne)
open SpreadCodedKroneckerDeterminant (integerCells)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_symm coded_isometry_trans)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadNeighborSplitWeak (width)
open SpreadNeighborSplitChart (id_integer)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm n}

theorem zero_diagonal (a b N : PTm n) :
    Γ ⊢[PRAAx] same (diagSplit a b qone zero N) (matId N) N N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_diagSplit,subst_matId,subst_qone]
  refine (diagSplit_at _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (matId_at _ _ _ hi hj).eqSymm)
  ipra_cases (eq_or_ne (var 1) (var 0)) as [d,h]
  · exact (splitDiagEntry_eq _ _ _ _ _ _ d).eqTrans
      ((splitDiagVal_tail _ _ _ _ _ (le_congr (zero_add zero).eqSymm (.eqRefl _) (zero_le _))).eqTrans
        (delta_equal _ _ d).eqSymm)
  · exact (splitDiagEntry_ne _ _ _ _ _ _ h).eqTrans (delta_unequal _ _ h).eqSymm

theorem zero_bases (s e p : PTm n) :
    Γ ⊢[PRAAx] integerCells (outbound s e p zero) (width s e) ⋏
      integerCells (inbound s e p zero) (width s e) := by
  have h := integral_frame (Γ := Γ) s e p (zero_le _)
  have d (a b : PTm n) := integerCells_congr_same (zero_diagonal a b (width s e))
    (id_integer (Γ := Γ) _)
  exact .andI (integerCells_rightMap h.andE₁ (d _ _))
    (integerCells_rightMap (d _ _) h.andE₂.andE₁)

def zeroMap (s e p q : PTm n) :=
  let N := width s e
  rightMap (inbound s e p zero) (outbound s e q zero) N N N

theorem zero_maps (s e q : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] maps s e p zero q zero (zeroMap s e p q) := by
  let N := width s e
  have a := coded_isometry_symm (towerLattice s e) (form s e p zero)
    (outbound s e p zero) (inbound s e p zero) N (canonicalCells_of_integerCells (tower_integer s e))
    (same_refl _ _ _) (inverse_transition s e hp (zero_le _)).andE₁
  exact .andI (integerCells_rightMap (zero_bases s e p).andE₂ (zero_bases s e q).andE₁)
    (.andI (coded_isometry_trans _ _ _ _ _ _ a (same_refl _ _ _))
      (coded_isometry_trans _ _ _ _ _ _ (partner_return s e hp (zero_le _)) (same_refl _ _ _)))

theorem zero_isometry (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] isometry s e p zero q zero (zeroMap s e p q) (zeroMap s e q p) := by
  have a := inverse_transition s e hp (zero_le _)
  have b := inverse_transition s e hq (zero_le _)
  exact .andI (zero_maps s e q hp) (.andI (zero_maps s e p hq)
    (inverse_compose (zero_bases s e p).andE₂ (zero_bases s e q).andE₂
      (.andI a.andE₂ a.andE₁) b))

theorem zero_related (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] related s e p zero q zero :=
  related_of_isometry s e hp (zero_le _) hq (zero_le _)
    (zero_isometry s e (le_trans (le_succ_self one) hp.andE₁)
      (le_trans (le_succ_self one) hq.andE₁))

#print axioms zero_diagonal
#print axioms zero_bases
#print axioms zero_maps
#print axioms zero_isometry
#print axioms zero_related

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
