import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDifference

/-! Test the action error against the pulled-back Gram matrix. The
result is controlled by precisely the two initial trace congruences. -/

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
open SpreadNeighborTraceForm (pull)
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p U : PTm n}

theorem partner_factor (G : PTm n) (h : Γ ⊢[PRAAx] intertwines X B Z N) :
    Γ ⊢[PRAAx] same (rightMap (pull G B N) Z N N N)
      (pull (rightMap G X N N N) B N) N N := by
  have t := chain (assoc G B Z N N N N)
    (chain (pre G N (flip (same_of_sameBit h))) (flip (assoc G X B N N N N)))
  exact chain (assoc (adjoint B N N) _ Z N N N N) (pre _ N t)

private theorem undo_error (D : PTm n) (hc : Γ ⊢[PRAAx] canonicalCells D N N)
    (v : Γ ⊢[PRAAx] same (rightMap F U N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (rightMap (pull A F N) (rightMap U D N N N) N N N)
      (rightMap (adjoint F N N) (rightMap A D N N N) N N N) N N := by
  have r := chain (flip (assoc F U D N N N N)) (chain (post D N v) (rightMap_id_left D N N hc))
  exact chain (assoc _ _ _ N N N N) (pre _ N (chain (assoc A F _ N N N N) (pre A N r)))

theorem test_error (X : PTm n)
    (v : Γ ⊢[PRAAx] same (rightMap F U N N N) (matId N) N N)
    (z : Γ ⊢[PRAAx] same (rightMap A Z N N N) B N N) :
    let D := obstruction Z F X N
    Γ ⊢[PRAAx] same (rightMap (pull A F N) (rightMap U D N N N) N N N)
      (matSub (pull B F N) (rightMap (pull A F N) X N N N) N N) N N := by
  let D := obstruction Z F X N
  have l := chain (flip (assoc A Z F N N N N)) (post F N z)
  have r := flip (assoc (Γ := Γ) A F X N N N N)
  have h := chain (rightMap_sub_right A _ _ N N N) (matSub_congr l r)
  exact chain (undo_error D (matSub_canonical _ _ _ _) v)
    (chain (pre _ N h) (chain (rightMap_sub_right _ _ _ _ _ _)
      (matSub_congr (same_refl _ _ _) (flip (assoc _ _ _ N N N N)))))

theorem test_residue (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] matIntegral p X N N)
    (v : Γ ⊢[PRAAx] same (rightMap F U N N N) (matId N) N N)
    (z : Γ ⊢[PRAAx] same (rightMap A Z N N N) B N N)
    (g : Γ ⊢[PRAAx] matDivisible p one (matSub (pull A F N) G N N) N N)
    (j : Γ ⊢[PRAAx] matDivisible p one (matSub (pull B F N) (rightMap G X N N N) N N) N N) :
    let D := obstruction Z F X N
    Γ ⊢[PRAAx] matDivisible p one (rightMap (pull A F N) (rightMap U D N N N) N N N) N N := by
  have t := matDivisible_of_same (flip (rightMap_sub_left _ _ _ _ _ _))
    (matDivisible_congr_exp (add_zero one) (matDivisible_rightMap hp g hx))
  exact matDivisible_of_same (chain (test_error X v z) (flip (common_subtrahend _ _ _ N)))
    (matDivisible_matSub hp j t)

#print axioms partner_factor
#print axioms test_error
#print axioms test_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
