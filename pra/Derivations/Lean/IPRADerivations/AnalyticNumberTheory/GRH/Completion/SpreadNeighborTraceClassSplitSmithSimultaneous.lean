import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPoles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTested
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithLocalInverse

/-! Simultaneous local lifting of both marked trace forms through every
power of the split prime. The initial Smith return is corrected once,
then the ordinary division-free Hensel lift is sufficient. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (canonicalCells_of_integerCells)
open GaussianRationalRightMapRank (subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (chain flip post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadNeighborSplitChart (halfRank progression)
open SpreadNeighborSplitWeak (width modulus seed)
open SpreadNeighborTraceForm (pull)
open SpreadCodedTraceFamily (omegaMat)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p k : PTm n}

open SpreadCodedTraceFamily (omegaMat_integer)

theorem defect_divisible (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] matDivisible p one (defect s e p k) (width s e) (width s e) := by
  let N := width s e
  let D := defect s e p k
  let V := towerBack s e p k
  let U := towerChart s e p k
  have f := integral_frame s e p hk
  ipra_rcases f as ⟨x,y,g,j⟩
  have b := tower_integer (Γ := Γ) s e
  have z := seed hp (canonicalCells_of_integerCells b) (matIntegral_of_integerCells hp b)
    (matIntegral_of_integerCells hp x) (matIntegral_of_integerCells hp y) g (chart_support s e hp hk a)
  have q := matDivisible_of_same (matSub_congr
    (pull_congr (same_form s e p k) (same_refl V N N)) (same_refl (towerLattice s e) N N)) z.andE₂
  have act := conjugate_forward (omegaMat (halfRank s e))
    (inverse_transition s e (le_trans (le_succ_self one) hp.andE₁) hk).andE₁
  have u := test_residue hp (matIntegral_of_integerCells hp (omegaMat_integer (halfRank s e))) j
    (partner_factor (towerLattice s e) act) q (partner_seed s e hp hk a)
  have r := local_inverse s e hp a
  have v := cancel_poles hp r.andE₁ r.andE₂ q (rightMap_canonical U D N N N) u
    (clear_defect s e hp hk)
  have hc : Γ ⊢[PRAAx] canonicalCells D N N := matSub_canonical _ _ _ _
  have h := chain (flip (assoc V U D N N N N)) (chain (post D N j) (rightMap_id_left _ _ _ hc))
  exact matDivisible_of_same (flip h) (matDivisible_congr_exp (zero_add one)
    (matDivisible_rightMap hp (matIntegral_of_integerCells hp y) v))

def simultaneousMap (s e p k r : PTm n) :=
  markedLift s e p k (projected s e p k) r

theorem simultaneous (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let N := width s e
    let R := simultaneousMap s e p k r
    Γ ⊢[PRAAx] matIntegral p R N N ⋏
      matDivisible p one (matSub R (towerBack s e p k) N N) N N ⋏
      marked s e p k R ⋏
      matDivisible p r (matSub (pull (form s e p k) R N) (towerLattice s e) N N) N N ⋏
      matDivisible p r (matSub (pull (partner s e p k) R N) (basePartner s e) N N) N N := by
  have h := projected_seed s e hp hk a (defect_divisible s e hp hk a)
  have t := marked_precision s e r hp hk a (projected_marked s e hp hk)
    (rightMap_canonical _ _ _ _ _) h.andE₁ h.andE₂.andE₂
  exact .andI t.andE₁ (.andI (SpreadNeighborSplitWeak.join hp t.andE₂.andE₁ h.andE₂.andE₁)
    t.andE₂.andE₂)

#print axioms defect_divisible
#print axioms simultaneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
