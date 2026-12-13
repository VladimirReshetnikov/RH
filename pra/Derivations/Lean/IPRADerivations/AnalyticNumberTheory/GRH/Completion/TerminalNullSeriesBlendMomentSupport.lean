import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMomentSum

/-! A nonzero sample combination requires an expansion coefficient
and an interpolation moment which are both nonzero at the same index. -/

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

theorem moment_product_cases (q c : PTm 1) :
    (multiply q c ≐ scalarZero) ∈ theory M x ∨
      neg (q ≐ scalarZero) ∈ theory M x ∧ neg (c ≐ scalarZero) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have split (u : PTm 1) : (u ≐ scalarZero) ∈ theory M x ∨ neg (u ≐ scalarZero) ∈ theory M x :=
    close (maximal M x) nil (eq_or_ne u scalarZero)
  rcases split q with zero|hq
  · have ctx := prepend zero nil
    exact .inl (close (maximal M x) ctx ((RationalAlgebra.multiply_congr (item ctx 0) (.eqRefl c)).eqTrans
      (TerminalJetExponential.multiply_zero_left _)))
  rcases split c with zero|hc
  · have ctx := prepend zero nil
    exact .inl (close (maximal M x) ctx ((RationalAlgebra.multiply_congr (.eqRefl q) (item ctx 0)).eqTrans
      (TerminalJetExponential.multiply_zero_right _)))
  exact .inr ⟨hq,hc⟩

theorem moment_support (g : Generated M x) (W V T Q : PTm 2) (A : PTm 3) (r m t j : PTm 1)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst3 (slotScalarMatrix V T) i j t ≐
        RationalFiniteFubini.row (TerminalJetChain.second Q A) i m t) ∈ theory M x)
    (nz : neg (columnScalar (sampleMatrix W V T) r t j ≐ scalarZero) ∈ theory M x) :
    ∃ l : PTm 1, lt l m ∈ theory M x ∧ neg (inst2 Q l t ≐ scalarZero) ∈ theory M x ∧
      neg (RationalFiniteFubini.column (TerminalJetChain.first W A) l r t ≐ scalarZero) ∈ theory M x := by
  by_contra none
  let K := TerminalJetChain.tensor W Q A
  have nil : Uses (theory M x) [] := by simp [Uses]
  have h : Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 (columnSumBody K) (var 0) (Syn.shift (pairT r t)) ≐ scalarZero) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,subst_scalarZero,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro l hl
    let c := RationalFiniteFubini.column (TerminalJetChain.first W A) l r t
    rcases moment_product_cases (M := M) (x := x) (inst2 Q l t) c with z|live
    · have ctx := prepend z nil
      exact close (maximal M x) ctx ((column_sum_at K l r t).eqTrans
        ((TerminalJetChain.column_value W Q A l r t).eqTrans (item ctx 0)))
    exact False.elim (none ⟨l,hl,live⟩)
  have ctx := prepend h (prepend (moment_sum g W V T Q A r m t j data) nil)
  exact nz (close (maximal M x) ctx ((item ctx 1).eqTrans
    (TerminalJetChain.sum_of_zero (columnSumBody K) m (pairT r t) (item ctx 0))))

#print axioms moment_product_cases
#print axioms moment_support

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
