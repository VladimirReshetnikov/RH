import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMomentSum

/-! Test integrality after applying the interpolation rule to each basis
vector. The weights themselves may have denominators divisible by the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at columnSumBody)
open GaussianRationalFubini (column_entry)
open RationalDeterminantPrimeIntegral (integralTerms integral_sum subst_integral)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem moment_integral (g : Generated M x) (W V T Q : PTm 2) (A : PTm 3) (p r m t j : PTm 1)
    (hp : prime p ∈ theory M x)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst3 (slotScalarMatrix V T) i j t ≐
        RationalFiniteFubini.row (TerminalJetChain.second Q A) i m t) ∈ theory M x)
    (terms : ∀ l : PTm 1, lt l m ∈ theory M x →
       integral p (multiply (inst2 Q l t)
         (RationalFiniteFubini.column (TerminalJetChain.first W A) l r t)) ∈ theory M x) :
    integral p (columnScalar (sampleMatrix W V T) r t j) ∈ theory M x := by
  let K := TerminalJetChain.tensor W Q A
  have nil : Uses (theory M x) [] := by simp [Uses]
  have h : integralTerms (columnSumBody K) p (pairT r t) m ∈ theory M x := by
    unfold integralTerms
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_integral,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro l hl
    have ctx := prepend (terms l hl) nil
    exact close (maximal M x) ctx (integral_congr p ((column_sum_at K l r t).eqTrans
      (TerminalJetChain.column_value W Q A l r t)) (item ctx 0))
  have eq := moment_sum g W V T Q A r m t j data
  have ctx := prepend hp (prepend h (prepend eq nil))
  exact close (maximal M x) ctx (integral_congr p (item ctx 2)
    (integral_sum (columnSumBody K) p (pairT r t) m (item ctx 0) (item ctx 1)))

#print axioms moment_integral

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
