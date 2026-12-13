import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSimultaneous

/-! At the split prime the two-form approximation is invertible
modulo p at every requested precision. Away from p the original
rational coordinates preserve both forms and the exact marking. -/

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

open SpreadCodedTraceFamily (omegaMat_canonical)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_symm)

theorem simultaneous_inverse (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let N := width s e
    let U := towerChart s e p k
    let R := simultaneousMap s e p k r
    Γ ⊢[PRAAx] matDivisible p one (matSub (rightMap U R N N N) (matId N) N N) N N ⋏
      matDivisible p one (matSub (rightMap R U N N N) (matId N) N N) N N := by
  have t := integral_frame s e p hk
  ipra_rcases t as ⟨x,_,l,v⟩
  exact inverse_mod hp (matIntegral_of_integerCells hp x) l v
    (simultaneous s e r hp hk a).andE₂.andE₁

theorem exact_away (s e : PTm n) {q : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hd : Γ ⊢[PRAAx] neg (dvd q p)) :
    let N := width s e
    let R := inbound s e p k
    Γ ⊢[PRAAx] matIntegral q R N N ⋏ marked s e p k R ⋏
      same (pull (form s e p k) R N) (towerLattice s e) N N ⋏
      same (pull (partner s e p k) R N) (basePartner s e) N N := by
  have v := (inverse_transition s e hp hk).andE₁
  have h := intertwine_same v (intertwine_id (omegaMat_canonical (halfRank s e)))
  have z := coded_isometry_symm (towerLattice s e) (form s e p k) (outbound s e p k)
    (inbound s e p k) (width s e) (integer_canonical (tower_integer s e)) (same_refl _ _ _) v
  exact .andI (transition_away s e hp hk hq hd).andE₂ (.andI h (.andI z (partner_return s e hp hk)))

#print axioms simultaneous_inverse
#print axioms exact_away

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
