import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithCorrector

/-! Recover divisibility or integrality of a matrix from a congruent
matrix. The canonical-cell guard makes subtraction reversible. -/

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
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalHorner (canonical qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr)
variable {p r : PTm n}

private theorem sub_twice (a : PTm n) {b : PTm n} (h : Γ ⊢[PRAAx] canonical b) :
    Γ ⊢[PRAAx] qsub a (qsub a b) ≐ b := by
  ipra_gauss_eq with [h]

private theorem add_back (b : PTm n) {a : PTm n} (h : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] qadd (qsub a b) b ≐ a := by
  ipra_gauss_eq with [h]

theorem divisible_tail (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonicalCells B N N)
    (u : Γ ⊢[PRAAx] matDivisible p r A N N)
    (v : Γ ⊢[PRAAx] matDivisible p r (matSub A B N N) N N) :
    Γ ⊢[PRAAx] matDivisible p r B N N := by
  refine matDivisible_of_same (flip ?_) (matDivisible_matSub hp u v)
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hc] using [subst_matSub,subst_canonicalCells]
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hi hj)).eqTrans
      (sub_twice _ (canonical_at hc hi hj)))

theorem divisible_head (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonicalCells A N N)
    (u : Γ ⊢[PRAAx] matDivisible p r B N N)
    (v : Γ ⊢[PRAAx] matDivisible p r (matSub A B N N) N N) :
    Γ ⊢[PRAAx] matDivisible p r A N N := by
  refine matDivisible_of_same (flip ?_) (matDivisible_matAdd hp v u)
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hc] using [subst_matAdd,subst_matSub,subst_canonicalCells]
  exact (matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    ((qadd_congr (matSub_at _ _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans
      (add_back _ (canonical_at hc hi hj)))

#print axioms divisible_tail
#print axioms divisible_head

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
