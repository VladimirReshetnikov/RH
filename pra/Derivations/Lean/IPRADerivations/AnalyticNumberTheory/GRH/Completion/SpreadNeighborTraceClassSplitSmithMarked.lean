import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithOrbitPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithGenerator

/-! Lift both ordinary trace forms at every precision once an integral
seed has exact action compatibility. The approximation hypothesis is
needed for the first form only. -/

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
open SpreadNeighborSplitChart (halfRank tower_data residual)
open SpreadNeighborSplitWeak (width modulus)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedTraceFamily (omegaMat omegaBarMat omegaMat_sub_id omegaMat_canonical)
open SpreadCodedTowerHenselSeed (towerLatticeInv)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p k : PTm n}

open SpreadCodedPAdicIntegrality
open SpreadCodedTowerHenselSeed (henselLiftOfApprox matIntegral_of_integerCells
  tower_conductor_hensel_at_precision_of_room)
open SpreadCodedTraceFamily (omegaMat_integer)
open SpreadNeighborSplitChart (progression tower_room)
open SpreadNeighborTraceForm (pull)

def markedLift (s e p k F r : PTm n) :=
  henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e)
    (form s e p k) (towerLattice s e) F (width s e) r

def marked (s e p k F : PTm n) : Fm PTm n :=
  let N := width s e
  let X := omegaMat (halfRank s e)
  intertwines X (rightMap (outbound s e p k) F N N N) X N

theorem marked_iteration (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (h : Γ ⊢[PRAAx] marked s e p k F) :
    Γ ⊢[PRAAx] marked s e p k (markedLift s e p k F r) := by
  have v := inverse_transition s e (le_trans (le_succ_self one) hp.andE₁) hk
  exact orbit_lift p (num 9239 * modulus s e) one r (omegaMat_canonical (halfRank s e))
    (omegaMat_sub_id _) (tower_action s e hp) (inverse_action s e hp) v.andE₂ v.andE₁ h

theorem marked_precision (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one)
    (h : Γ ⊢[PRAAx] marked s e p k F)
    (hc : Γ ⊢[PRAAx] canonicalCells F (width s e) (width s e))
    (hf : Γ ⊢[PRAAx] matIntegral p F (width s e) (width s e))
    (hi : Γ ⊢[PRAAx] matDivisible p one
      (matSub (pull (form s e p k) F (width s e)) (towerLattice s e) (width s e) (width s e))
        (width s e) (width s e)) :
    let N := width s e
    let R := markedLift s e p k F r
    Γ ⊢[PRAAx] matIntegral p R N N ⋏ matDivisible p one (matSub R F N N) N N ⋏
      marked s e p k R ⋏
      matDivisible p r (matSub (pull (form s e p k) R N) (towerLattice s e) N N) N N ⋏
      matDivisible p r (matSub (pull (partner s e p k) R N) (basePartner s e) N N) N N := by
  have t := tower_conductor_hensel_at_precision_of_room s e p one (form s e p k) F r hp
    (le_refl one) (tower_room s e hp a).andE₂ (adapted_package s e hp hk a).andE₂.andE₁ hc hf hi
  have m := marked_iteration s e r hp hk h
  have z := second_precision (G := towerLattice s e) (B := outbound s e p k)
    (F := markedLift s e p k F r) hp (matIntegral_of_integerCells hp (omegaMat_integer (halfRank s e)))
    m t.andE₁
  exact .andI t.andE₂.andE₁ (.andI t.andE₂.andE₂ (.andI m (.andI t.andE₁ z)))

#print axioms marked_iteration
#print axioms marked_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
