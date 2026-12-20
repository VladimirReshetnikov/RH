import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithMarked

/-! A single first-digit commutator estimate is sufficient to produce
a p-integral marked seed. Only the original Smith return and the
quadratic generator occur in that estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (canonicalCells_of_integerCells)
open GaussianRationalRightMapRank (subst_rightMap)
open SpreadCodedMatrixAlgebra
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadNeighborSplitChart (halfRank progression tower_room above_disc)
open SpreadNeighborSplitWeak (width modulus seed change_chart)
open SpreadNeighborTraceForm (pull)
open SpreadCodedTraceFamily (omegaMat)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p k : PTm n}

def transported (s e p k : PTm n) :=
  conjugate (omegaMat (halfRank s e)) (outbound s e p k) (inbound s e p k) (width s e)

def defect (s e p k : PTm n) :=
  obstruction (transported s e p k) (towerBack s e p k) (omegaMat (halfRank s e)) (width s e)

def projected (s e p k : PTm n) :=
  correctSeed (transported s e p k) (towerBack s e p k) (halfRank s e)

theorem projected_marked (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    Γ ⊢[PRAAx] marked s e p k (projected s e p k) :=
  correct_marking (towerBack s e p k) (conjugate_forward (omegaMat (halfRank s e))
    (inverse_transition s e (le_trans (le_succ_self one) hp.andE₁) hk).andE₁)

theorem projected_seed (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one)
    (h : Γ ⊢[PRAAx] matDivisible p one (defect s e p k) (width s e) (width s e)) :
    let N := width s e
    let F := projected s e p k
    Γ ⊢[PRAAx] matIntegral p F N N ⋏
      matDivisible p one (matSub F (towerBack s e p k) N N) N N ⋏
      matDivisible p one (matSub (pull (form s e p k) F N) (towerLattice s e) N N) N N := by
  have t := integral_frame s e p hk
  ipra_rcases t as ⟨x,y,g,_⟩
  have v := normalizer_integral (halfRank s e) hp (above_disc hp (tower_room s e hp a).andE₁ a)
  have d := matDivisible_of_same (correction_value (transported s e p k) (canonicalCells_of_integerCells y))
    (matDivisible_congr_exp (add_zero one) (matDivisible_rightMap hp h v))
  have c : Γ ⊢[PRAAx] canonicalCells (projected s e p k) (width s e) (width s e) :=
    rightMap_canonical _ _ _ _ _
  have f := matIntegral_of_integerCells hp y
  have u := divisible_head hp c f (matIntegral_of_divisible hp d)
  have b := tower_integer (Γ := Γ) s e
  have z := seed hp (canonicalCells_of_integerCells b) (matIntegral_of_integerCells hp b)
    (matIntegral_of_integerCells hp x) f g (chart_support s e hp hk a)
  have q := matDivisible_of_same (matSub_congr
    (pull_congr (same_form s e p k) (same_refl (towerBack s e p k) _ _))
    (same_refl (towerLattice s e) _ _)) z.andE₂
  have j := matIntegral_of_integerCells hp (adapted_package s e hp hk a).andE₁
  exact .andI u (.andI d (SpreadNeighborSplitWeak.join hp (change_chart hp j u f d) q))

#print axioms projected_marked
#print axioms projected_seed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
