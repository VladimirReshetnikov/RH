import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeChecks

/-! Locate the primes requiring a relation by a positive signed debit or a divisor of an entry denominator in the unpowered corrected matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated all_iff)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow subst_integralRow subst_integral)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalSupMetric (denominatorOf)

variable {M : PRAModel} {x : M.V}

def pole (Ω : Set (Fm PTm 1)) (p A m : PTm 1) :=
  ∃ i j : PTm 1, lt i m ∈ Ω ∧ lt j m ∈ Ω ∧ dvd p (denominatorOf (cell A i j)) ∈ Ω

theorem integral_iff (gen : Generated M x) (p A m : PTm 1) :
    integralMatrix p A m ∈ theory M x ↔ ¬ pole (theory M x) p A m := by
  rw [integralMatrix,all_iff gen]
  have row_iff (i : PTm 1) : integralRow p A m i ∈ theory M x ↔
      ∀ j : PTm 1, lt j m ∈ theory M x → dvd p (denominatorOf (cell A i j)) ∉ theory M x := by
    rw [integralRow,all_iff gen]
    simp only [Fm.subst_imp,subst_lt,subst_integral,subst_cell,Syn.subst_var,
      Syn.subst_inst_shift,Syn.inst_zero]
    exact Iff.rfl
  simp only [Fm.subst_imp,subst_lt,subst_integralRow,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  constructor
  · rintro H ⟨i,j,hi,hj,d⟩
    exact (row_iff i).mp (H i hi) j hj d
  · intro h i hi
    exact (row_iff i).mpr fun j hj d => h ⟨i,j,hi,hj,d⟩

#print axioms integral_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
