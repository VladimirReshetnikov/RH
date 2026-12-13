import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakSeed

/-!
# Finite precision in the inverse chart

Pullback of integral forms respects entrywise congruence of both the form
and the chart. This lets a finite modular chart replace an exact inverse.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalSyntheticDivision (qone qmul_congr subst_qone)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalNaturalScale (naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedLatticeGeometry

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain pre flip)
open SpreadOrthogonalProjector (adjoint)

private theorem triangle (x y z : PTm n) :
    Γ ⊢[PRAAx] qsub x z ≐ qadd (qsub x y) (qsub y z) := by
  ipra_gauss_eq

theorem join {p m X Y Z N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matDivisible p m (matSub X Y N N) N N)
    (b : Γ ⊢[PRAAx] matDivisible p m (matSub Y Z N N) N N) :
    Γ ⊢[PRAAx] matDivisible p m (matSub X Z N N) N N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, a, b] using [subst_prime, subst_matDivisible, subst_matSub]
  have ab := qDivisible_congr _ _ (matSub_at _ _ _ _ _ _ hi hj) (matDivisible_at a hi hj)
  have bc := qDivisible_congr _ _ (matSub_at _ _ _ _ _ _ hi hj) (matDivisible_at b hi hj)
  exact qDivisible_congr _ _ ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (triangle _ _ _)).eqSymm (qDivisible_qadd hp ab bc)

theorem change_chart {p m K X Y N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] matIntegral p K N N) (hx : Γ ⊢[PRAAx] matIntegral p X N N)
    (hy : Γ ⊢[PRAAx] matIntegral p Y N N)
    (d : Γ ⊢[PRAAx] matDivisible p m (matSub X Y N N) N N) :
    Γ ⊢[PRAAx] matDivisible p m (matSub (pull K X N) (pull K Y N) N N) N N := by
  have a := matDivisible_of_same (flip (adjoint_sub X Y N N)) (matDivisible_adjoint hp d)
  have b := matDivisible_congr_exp (add_zero m)
    (matDivisible_rightMap hp a (matIntegral_rightMap hp ht hx))
  have c := matDivisible_of_same (flip (rightMap_sub_left _ _ _ _ _ _)) b
  have h := matDivisible_congr_exp (zero_add m) (matDivisible_rightMap hp ht d)
  have j := matDivisible_of_same (flip (rightMap_sub_right _ _ _ _ _ _)) h
  have t := matDivisible_congr_exp (zero_add m)
    (matDivisible_rightMap hp (matDivisible_adjoint hp hy) j)
  exact join hp c (matDivisible_of_same (flip (rightMap_sub_right _ _ _ _ _ _)) t)

theorem approximate_seed {p m k K U F N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonicalCells K N N) (ht : Γ ⊢[PRAAx] matIntegral p K N N)
    (hu : Γ ⊢[PRAAx] matIntegral p U N N) (hf : Γ ⊢[PRAAx] matIntegral p F N N)
    (inv : Γ ⊢[PRAAx] matDivisible p m (matSub (rightMap U F N N N) (matId N) N N) N N)
    (h : Γ ⊢[PRAAx] model p m k (pull K U N) N) :
    let G' := scaled p k (pull K U N) N
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p m (matSub (pull G' F N) K N N) N N := by
  have g := model_precision hp h (rightMap_canonical _ _ _ _ _) (matIntegral_pull hp ht hu)
  have x := transfer hp hf g.andE₂ (same_refl _ _ _)
  have y := change_chart hp ht (matIntegral_rightMap hp hu hf) (matIntegral_matId p N hp) inv
  have z := matSub_congr (SpreadNeighborTraceForm.compose (Γ := Γ) K U F N)
    (SpreadCodedSplitNeighborDeterminant.coded_isometry_refl K N hc)
  exact .andI g.andE₁ (join hp x (matDivisible_of_same (flip z) y))

#print axioms approximate_seed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
