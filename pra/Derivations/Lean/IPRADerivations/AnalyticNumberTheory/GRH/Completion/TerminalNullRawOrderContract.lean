import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentShared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMatch

/-! Move a linear rule through a polynomial expansion of the sampled scalar itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalPrimeValuation (nonzero)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)
open TerminalJetChain (second)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at columnSumBody)
open RationalDeterminantPrimeIntegral (integralTerms integral_sum subst_integral)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem weighted_sum (g : Generated M x) (W Y B : PTm 2) (A : PTm 3) (r m t : PTm 1)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst2 Y i t ≐ RationalFiniteFubini.row (second B A) i m t) ∈ theory M x) :
    (RationalFiniteSum.sum (blendBody W Y) r t ≐
      columnFirst (TerminalJetChain.tensor W B A) r m t) ∈ theory M x := by
  let K := TerminalJetChain.tensor W B A
  have nil : Uses (theory M x) [] := by simp [Uses]
  have eq : (RationalFiniteSum.sum (blendBody W Y) r t ≐ rowFirst K r m t) ∈ theory M x := by
    refine sum_in_model g _ _ _ _ _ ?_
    intro i hi
    rw [blend_body_at]
    have ctx := prepend (data i hi) nil
    exact close (maximal M x) ctx ((RationalAlgebra.multiply_congr (.eqRefl _) (item ctx 0)).eqTrans
      ((row_sum_at _ _ _ _).eqTrans (TerminalJetChain.row_value W B A i m t)).eqSymm)
  have ctx := prepend eq nil
  exact close (maximal M x) ctx ((item ctx 0).eqTrans (RationalFiniteFubini.fubini K r m t))

#print axioms weighted_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
