import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryPrimitive

/-! The rational point attached to a rank-one isometry cannot be the origin. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}

open Slim (basis)
theorem origin_flat (h : Γ ⊢[PRAAx] inverses A B G H u)
    (f : Γ ⊢[PRAAx] canonicalCells H u u) (m : Γ ⊢[PRAAx] single B u) (hu : Γ ⊢[PRAAx] lt zero u)
    (a : Γ ⊢[PRAAx] cell (rightMap G B u u u) zero zero ≐ qzero)
    (b : Γ ⊢[PRAAx] cell (rightMap H B u u u) zero zero ≐ qzero) :
    Γ ⊢[PRAAx] flat H u zero := by
  unfold flat
  ipra_enter [hj] with [h,f,m,hu,a,b] using [subst_inverses,subst_canonicalCells,subst_single,
    subst_cell,subst_rightMap,subst_qzero]
  exact at_origin h f m hu a b hj

theorem nonzero (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
    (hu : Γ ⊢[PRAAx] le one (halfRank s e)) (h : Γ ⊢[PRAAx] isometry s e p zero q one X Y) :
    let B := imag s e p zero q one X
    Γ ⊢[PRAAx] neg ((coordinate s e (real s e q one p zero Y) B ≐ qzero) ⋏
      (coordinate s e (imag s e q one p zero Y) B ≐ qzero)) := by
  have g := inverse_blocks s e hp (prime_pos hq) hu h
  have b := supported s e p (prime_pos hq) h.andE₁
  exact .impI (no_flat s e hp.wk hq.wk hu.wk h.wk (le_refl one)
    (origin_flat g.wk (rightMap_canonical _ _ _ _ _) b.wk hu.wk Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms origin_flat
#print axioms nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
