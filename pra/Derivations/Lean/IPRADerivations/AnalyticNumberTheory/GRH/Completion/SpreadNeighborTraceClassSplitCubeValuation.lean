import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeTable
import IPRADerivations.Foundations.ChineseRemainder

/-! Transfer from ordinary modular identities to the coded p-adic valuation.
The conversion uses a denominator-one rational for each natural lift. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalMetric (qsub)
open SpreadCodedKroneckerDeterminant (isIntCell_natural)
open SpreadCodedTowerHenselSeed (qIntegral_of_isIntCell qDivisible_naturalPoint_pow)

theorem multiple (hp : Γ ⊢[PRAAx] prime p) (k x : PTm n) :
    Γ ⊢[PRAAx] qDivisible p k (naturalPoint (pw p k*x)) :=
  qDivisible_congr _ _ (natural_point_mul _ _)
    (qDivisible_congr_exp _ _ (add_zero _)
      (qDivisible_qmul hp (qDivisible_naturalPoint_pow hp k)
        (qIntegral_of_isIntCell hp (isIntCell_natural x))))

private theorem difference {a b c d : PTm n}
    (h : Γ ⊢[PRAAx] qadd a c ≐ qadd b d) :
    Γ ⊢[PRAAx] qsub a b ≐ qsub d c := by
  refine Prf.eqTrans ?_ ((qsub_congr h (.eqRefl (qadd b c))).eqTrans ?_)
  · ipra_gauss_eq
  · ipra_gauss_eq

theorem valuation {M : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] M ≐ succ (pred M)) (e : Γ ⊢[PRAAx] M ≐ pw p k)
    (r : Γ ⊢[PRAAx] rem x M ≐ rem y M) :
    Γ ⊢[PRAAx] qDivisible p k (qsub (naturalPoint x) (naturalPoint y)) := by
  have s : Γ ⊢[PRAAx] x + pw p k*quo y M ≐ y + pw p k*quo x M :=
    (congrAdd (.eqRefl _) (congrMul e.eqSymm (.eqRefl _))).eqTrans
      ((eq_add_quo_of_rem_eq u r).eqTrans (congrAdd (.eqRefl _) (congrMul e (.eqRefl _))))
  have h := (natural_point_add _ _ (Γ := Γ)).eqTrans
    ((natural_congr s).eqTrans (natural_point_add _ _).eqSymm)
  exact qDivisible_congr p k (difference h).eqSymm
    (qDivisible_qsub hp (multiple hp _ _) (multiple hp _ _))

theorem value_zero {M : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] M ≐ succ (pred M)) (e : Γ ⊢[PRAAx] M ≐ pw p k)
    (r : Γ ⊢[PRAAx] dvd M x) :
    Γ ⊢[PRAAx] qDivisible p k (naturalPoint x) :=
  qDivisible_congr p k
    (natural_congr ((eq_of_dvd' u r).eqTrans (congrMul e (.eqRefl _)))).eqSymm
    (multiple hp _ _)

#print axioms valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
