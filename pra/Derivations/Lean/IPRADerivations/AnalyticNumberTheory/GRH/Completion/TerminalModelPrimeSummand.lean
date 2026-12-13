import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeExceptions

/-! Extract a nonzero summand from a positive sum in a generated model. The witness term may depend on the model, even when the sum has nonstandard length. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open Primes (prime)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem summand (gen : Generated M x) (f : PTm 2) (N y : PTm 1)
    (h : (ap2 (sumF f) N y ≐ zero) ∉ theory M x) :
    ∃ i : PTm 1, lt i N ∈ theory M x ∧ (inst2 f i y ≐ zero) ∉ theory M x := by
  by_contra! empty
  have each : Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 f (var 0) (Syn.shift y) ≐ zero)) ∈
      theory M x := by
    rw [all_iff gen]
    intro i
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift,PTm.subst_zero]
    exact empty i
  exact h (close (maximal M x) (prepend each (by simp [Uses] : Uses (theory M x) []))
    (sum_zero_of_bounded f y N .hyp0))

theorem factors {A B : PTm 1} (h : (A*B ≐ zero) ∉ theory M x) :
    (A ≐ zero) ∉ theory M x ∧ (B ≐ zero) ∉ theory M x := by
  have empty : Uses (theory M x) [] := by simp [Uses]
  exact ⟨fun e => h (close (maximal M x) (prepend e empty) (mul_eq_zero_of_left .hyp0)),
    fun e => h (close (maximal M x) (prepend e empty) (mul_eq_zero_of_right .hyp0))⟩

theorem parts {A B : PTm 1} (h : (A+B ≐ zero) ∉ theory M x) :
    (A ≐ zero) ∉ theory M x ∨ (B ≐ zero) ∉ theory M x := by
  by_contra! empty
  have use := prepend empty.1 (prepend empty.2 (by simp [Uses] : Uses (theory M x) []))
  exact h (close (maximal M x) use ((congrAdd .hyp0 .hyp1).eqTrans (zero_add _)))

theorem read_at {A B : PTm 1} (h : (A ≐ zero) ∉ theory M x)
    (e : ([] : List (Fm PTm 1)) ⊢[PRAAx] A ≐ B) :
    (B ≐ zero) ∉ theory M x := by
  intro b
  exact h (close (maximal M x) (prepend b (by simp [Uses] : Uses (theory M x) []))
    (e.wk.eqTrans .hyp0))

#print axioms summand
#print axioms factors
#print axioms parts
#print axioms read_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
