import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAway

/-! At every prime away from p, the visible rational change of
coordinates and its inverse are both integral. Both compositions
are exact and the return map is an exact isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadMatrixTrace (same chain pre post flip subst_same)
open GaussianRationalHorner (subst_qmul subst_qadd subst_qzero)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalFiberVandermonde (subst_table subst_delta)
open SpreadCodedCyclotomicGramInverse (subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (subst_supported)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (width neighbor)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalPowerAlgebra (qmul_commutative)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit)
open SpreadCodedTowerHenselSeed (qIntegral_of_isIntCell)
open GaussianRationalHorner (ofGaussian_canonical)
variable {q : PTm n}

open SpreadMatrixTrace (assoc)
open SpreadNeighborTraceForm (compose)
open SpreadCodedShellBounds (diagSplit_mul_inv)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_symm)
open SpreadCodedLatticeGeometry (diagSplit_canonical)

def outbound (s e p k : PTm n) :=
  let u := width s e
  rightMap (towerChart s e p k) (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k u) u u u

def inbound (s e p k : PTm n) :=
  let u := width s e
  rightMap (diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k u) (towerBack s e p k) u u u

private theorem composite_inverse (ha : Γ ⊢[PRAAx] same (rightMap A B u u u) (matId u) u u)
    (hx : Γ ⊢[PRAAx] same (rightMap X Y u u u) (matId u) u u)
    (hb : Γ ⊢[PRAAx] canonicalCells B u u) :
    Γ ⊢[PRAAx] same (rightMap (rightMap A X u u u) (rightMap Y B u u u) u u u) (matId u) u u :=
  chain (assoc A X _ u u u u) (chain (pre A u (chain (flip (assoc X Y B u u u u))
    (chain (post B u hx) (rightMap_id_left _ _ _ hb)))) ha)

theorem inverse_transition (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let U := outbound s e p k
    let F := inbound s e p k
    let N := width s e
    Γ ⊢[PRAAx] same (rightMap U F N N N) (matId N) N N ⋏
      same (rightMap F U N N N) (matId N) N N := by
  have h := integral_frame s e p hk
  ipra_rcases h as ⟨_,b,c,d⟩
  have v := qmul_naturalPoint_ofGaussian_oneCode hp
  have a := GaussianIntegerCell.canonical_of_isIntCell (Γ := Γ) (isIntCell_natural p)
  exact .andI (composite_inverse c (diagSplit_mul_inv v _ _) (integer_canonical b))
    (composite_inverse (diagSplit_mul_inv ((qmul_commutative _ _).eqTrans v) _ _) d
      (diagSplit_canonical a (ofGaussian_canonical _ _ hp)
        GaussianRationalSyntheticDivision.qone_canonical _ _))

theorem return_isometry (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    let G' := neighbor s e (towerChart s e p k) p k
    Γ ⊢[PRAAx] same (pull G' (inbound s e p k) N) (towerLattice s e) N N :=
  coded_isometry_symm _ _ (outbound s e p k) _ _ (integer_canonical (tower_integer s e))
    (compose _ _ _ _) (inverse_transition s e hp hk).andE₁

theorem transition_away (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] prime q)
    (hd : Γ ⊢[PRAAx] neg (dvd q p)) :
    let N := width s e
    Γ ⊢[PRAAx] matIntegral q (outbound s e p k) N N ⋏ matIntegral q (inbound s e p k) N N := by
  have h := integral_frame s e p hk
  have a := qIntegral_of_isIntCell hq (isIntCell_natural p)
  have b := reciprocal_integral hp hq hd
  exact .andI (matIntegral_rightMap hq (matIntegral_of_integerCells hq h.andE₁)
    (diagonal_integral k _ hq a b)) (matIntegral_rightMap hq (diagonal_integral k _ hq b a)
      (matIntegral_of_integerCells hq h.andE₂.andE₁))

#print axioms inverse_transition
#print axioms return_isometry
#print axioms transition_away

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
