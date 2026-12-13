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
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open SpreadNeighborOrdinaryBlock (lt_two_cases)
open RationalArithmetic (select select_zero select_one)
variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (model modelRow supported subst_supported fixed)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (width modulus gram neighbor tower_determinant hensel_of_model)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells henselLiftOfApprox towerLatticeInv)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (ofGaussian)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)
open SpreadNeighborSplitWeak (factor middle blocks)
open SpreadCodedLatticeGeometry (splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail
  qDivisible_mul_prime qDivisible_mul_inv_prime)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit diagSplit_at splitDiagEntry_eq splitDiagEntry_ne)
open SpreadCodedTowerHenselSeed (qIntegral_of_isIntCell)
open GaussianRationalHorner (ofGaussian_canonical ofGaussian_represents)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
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
  have a := canonical_congr (eq_signed_of_isIntCell (Γ := Γ) (isIntCell_natural p))
    (SourceCoefficientReductionSignedScalar.signed_canonical _ _)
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
