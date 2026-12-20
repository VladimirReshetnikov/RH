import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianProductCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPolar

/-! The scheduled prime exceeds two. Divide the polarized binary
diagonal by two without losing any p-adic precision. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadMatrixTrace (subst_same)
open GaussianRationalHorner (subst_qmul qadd subst_qadd subst_qzero canonical)
open GaussianRationalSyntheticDivision (subst_qone)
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
open SpreadNeighborOrdinaryBlock (block)


theorem halve_valuation (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt (num 9239) p)
    (hx : Γ ⊢[PRAAx] canonical x) (h : Γ ⊢[PRAAx] qDivisible p r (qadd x x)) :
    Γ ⊢[PRAAx] qDivisible p r x := by
  have d : Γ ⊢[PRAAx] neg (dvd p two) := by
    have h : Γ ⊢[PRAAx] lt two p := by ipra_le! with [hl]
    have e := LeanProofs.IPRA.AnalyticNumberTheory.Euler.rem_small hp.andE₁ h
    exact .impI (lt_irrefl zero _
      (le_congr (.eqRefl _) (e.wk.eqSymm.eqTrans Prf.hyp0) Common.one_le_two))
  have a := reciprocal_integral Common.one_le_two hp d
  have b := qDivisible_congr _ _ (GaussianProductCancellation.twice_scalar x).eqSymm h
  have u := qDivisible_congr_exp _ _ (zero_add r) (qDivisible_qmul hp a b)
  exact qDivisible_congr _ _ (GaussianProductCancellation.divide_natural Common.one_le_two hx) u

theorem mixed_valuation (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt (num 9239) p)
    (hx : Γ ⊢[PRAAx] integerCells X two) (hi : Γ ⊢[PRAAx] lt i two)
    (h : Γ ⊢[PRAAx] qDivisible p r (cell (pull block X two) i i)) :
    Γ ⊢[PRAAx] qDivisible p r (cell (pull mixedBlock X two) i i) :=
  halve_valuation hp hl (canonical_at (rightMap_canonical _ _ _ _ _) hi hi)
    (qDivisible_congr _ _ (mixed_double hx hi).eqSymm h)

#print axioms halve_valuation
#print axioms mixed_valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
