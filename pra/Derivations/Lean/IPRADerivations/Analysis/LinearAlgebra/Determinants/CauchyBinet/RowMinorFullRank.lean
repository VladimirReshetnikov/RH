import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowCauchyBinet
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorSupport
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNonzeroSummand

/-! # Finding a nonzero maximal minor of a full-column-rank table

A left inverse makes the rectangular Cauchy–Binet sum equal to one.
Searching for its first nonzero summand gives a bounded, increasing word
whose selected determinant is nonzero. -/

namespace LeanProofs.IPRA.Analysis.GaussianRowMinorFullRank

open_ipra exports
open GaussianRationalHorner (qzero)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalNonzeroSummand (firstNonzero first_nonzero_of_sum)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_right)
open GaussianScalarRectangularDeterminant (orderedData)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinor (minorDet)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows)
open GaussianScalarDeterminantFullRank (rectangularLeftInverse rectangular_left_inverse_det)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowCauchyBinet
  (groupedBody groupedSum grouped_body_kept grouped_body_skipped rectangular_cauchy_binet_all)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowIncreasing (increasingWordBit increasing_rows_bit_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorSupport (minorSupportBit support_of_increasing_nonzero)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- First increasing minor product with nonzero value in the rectangular Cauchy–Binet sum. -/
def supportedMinorIndex (A R N : PTm n) : PTm n :=
  firstNonzero groupedBody (pw R N) (orderedData (rectangularLeftInverse A R N) A R N)

/-- On a full-column-rank matrix the bounded search yields an actual retained maximal minor. -/
theorem supported_minor_of_full_rank (A R N : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hr : Γ ⊢[PRAAx] rank A R N ≐ N) :
    let j := supportedMinorIndex A R N
    Γ ⊢[PRAAx] lt j (pw R N) ⋏ (minorSupportBit A R N j ≐ one ⋏ neg (minorDet A R N j ≐ qzero)) := by
  intro j
  let C := rectangularLeftInverse A R N
  let x := orderedData C A R N
  have total : Γ ⊢[PRAAx] groupedSum C A R N ≐ qone :=
    (rectangular_cauchy_binet_all C A R N).eqSymm.eqTrans (rectangular_left_inverse_det A R N hA hr)
  have nonzero : Γ ⊢[PRAAx] neg (groupedSum C A R N ≐ qzero) := by
    refine .impI ?_
    exact Prf.impE gaussian_one_nonzero (total.wk.eqSymm.eqTrans Prf.hyp0)
  have found := first_nonzero_of_sum groupedBody (pw R N) x nonzero
  have offOrOn := increasing_rows_bit_cases (Γ := Γ) (digitRows R N j) N
  have increasing : Γ ⊢[PRAAx] increasingWordBit R N j ≐ one := by
    refine .orE offOrOn ?_ Prf.hyp0
    exact .botE _ (.impE found.andE₂.wk (grouped_body_skipped C A R N j Prf.hyp0))
  have nonzeroMinor : Γ ⊢[PRAAx] neg (minorDet A R N j ≐ qzero) := by
    refine .impI ?_
    have term := grouped_body_kept C A R N j increasing
    exact .impE found.andE₂.wk
      (term.wk.eqTrans ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _)))
  exact found.andE₁.andI ((support_of_increasing_nonzero increasing nonzeroMinor).andI nonzeroMinor)

#print axioms supported_minor_of_full_rank

end LeanProofs.IPRA.Analysis.GaussianRowMinorFullRank

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawRestrictedMinor

export LeanProofs.IPRA.Analysis.GaussianRowMinorFullRank
  (supportedMinorIndex supported_minor_of_full_rank)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawRestrictedMinor
