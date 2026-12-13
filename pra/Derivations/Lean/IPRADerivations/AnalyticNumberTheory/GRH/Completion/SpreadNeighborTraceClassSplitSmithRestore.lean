import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDescale

/-! Recover the two rational trace isometries from the integral
CM similitude equations. The second trace follows from CM
linearity, so it need not be checked separately. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc read subst_same)
open SpreadNeighborSplitChart (halfRank progression)
open SpreadNeighborSplitWeak (width modulus)
open SpreadNeighborTraceForm (pull compose)
open SpreadCodedKroneckerDeterminant (integerCells integerRow integerCells_at isIntCell_congr
  subst_integerCells subst_isIntCell isIntCell_natural isIntCell_qmul isIntCell_qone)
open SpreadCodedTowerHenselSeed (towerLatticeInv point_naturalPoint qmul_naturalPoint_ofGaussian_oneCode)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadOrthogonalProjector (adjoint)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c p k q j i : PTm n}
open SpreadCodedTraceFamily (omegaMat omegaMat_canonical codedRealify matZero matZero_canonical
  matZero_at codedTraceForm codedTraceForm_inj codedTraceForm_pull matScale_kron_right
  tower_lattice_eq_codedTraceForm tower_commute_of_two_forms codedRealify_of_commute_omegaMat
  okPull0 okPull1 okPull0_canonical okPull1_canonical unrealify0 unrealify1
  unrealify0_integer unrealify1_integer)
open SpreadNeighborSplitChart (residual)
open SpreadCodedTraceFamily (coded_trace_family_of_hermitian_isometry codedRealify_canonical codedRealify_congr)

theorem tower_scale (s e c : PTm n) :
    let W := halfRank s e
    let N := width s e
    let Z := matZero W W
    Γ ⊢[PRAAx] same (clearMap (towerLattice s e) c N)
      (codedTraceForm (clearMap (residual s e) c W) Z W) N N :=
  chain (matScale_congr (.eqRefl _) (tower_lattice_eq_codedTraceForm _ _))
    (chain (trace_scale _ _ _ _) (pre _ _ (codedRealify_congr (same_refl _ _ _) (zero_scale _ _))))

def rationalCM (s e c A B : PTm n) :=
  divideMap (codedRealify A B (halfRank s e)) c (width s e)

theorem rational_cm (s e : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] similitude s e c A B) :
    let N := width s e
    let V := rationalCM s e c A B
    Γ ⊢[PRAAx] same (pull (towerLattice s e) V N) (towerLattice s e) N N ⋏
      same (pull (basePartner s e) V N) (basePartner s e) N N := by
  intro N V
  let W := halfRank s e
  let U := codedRealify A B W
  let T := omegaMat W
  have u := codedRealify_canonical (Γ := Γ) A B W
  have pair := coded_trace_family_of_hermitian_isometry (integer_canonical a)
    (integer_canonical b) h.andE₁ h.andE₂
  have g := tower_lattice_eq_codedTraceForm (Γ := Γ) s e
  have sc := tower_scale (Γ := Γ) s e (c*c)
  have f := chain (pull_congr g (same_refl U N N)) (chain pair.andE₁ (flip sc))
  have r := chain (pull_congr (post T N g) (same_refl U N N))
    (chain pair.andE₂ (chain (post T N (flip sc)) (rightMap_scale_left _ _ _ _ _ _)))
  exact .andI (divide_pull hc u (integer_canonical (tower_integer _ _)) f)
    (divide_pull hc u (rightMap_canonical _ _ _ _ _) r)

#print axioms tower_scale
#print axioms rational_cm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
