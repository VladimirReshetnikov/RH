import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionModel

/-! Summing any number of coefficients at the same grade preserves the
required divisibility. Only the residue modulo p of the sum is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

def gradedSummands (f : PTm 2) (p V D I G N y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    gradedEquations (Syn.shift p) (Syn.shift V) (Syn.shift D) (Syn.shift I) (Syn.shift G)
      (inst2 f (var 0) (Syn.shift y)))

private theorem sum_low (f : PTm 2) (p V D I G N y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (low : Γ ⊢[PRAAx] lt G (V*I))
    (rows : Γ ⊢[PRAAx] gradedSummands f p V D I G N y) :
    Γ ⊢[PRAAx] dvd p (ap2 (sumF f) N y) := by
  have pos := Common.pos_of_two_le hp.andE₁
  refine DiophantineNumberTheory.SignedDivisibility.dvd_natural_sum f p N y (le_trans Common.one_le_two hp.andE₁) ?_
  ipra_enter [hi] with [pos,low]
  have e := (rows.allOpen.wk.impE hi).andE₂
  ipra_rw [graded_factor_low _ _ _ low,Common.pw_one] at e
  exact dvd_of_eq' pos e

theorem sum_grade_prf (f : PTm 2) (p V D I G z N y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D)
    (eq : Γ ⊢[PRAAx] rem z p ≐ rem (ap2 (sumF f) N y) p)
    (rows : Γ ⊢[PRAAx] gradedSummands f p V D I G N y) :
    Γ ⊢[PRAAx] gradedEquations p V D I G z := by
  refine .andI (graded_shift V D I G hI) (graded_scalar p V I G z hp ?_)
  ipra_cases (lt_or_le G (V*I)) as [low,high] with [hp,eq,rows]
  · exact .orI₁ (eq.eqTrans (sum_low f p V D I G N y hp low rows))
  · exact .orI₂ high

theorem sum_grade {M : PRAModel} {x : M.V} (gen : Generated M x) (f : PTm 2)
    (p V D I G z N y : PTm 1)
    (hp : prime p ∈ theory M x) (hI : le I D ∈ theory M x)
    (eq : (rem z p ≐ rem (ap2 (sumF f) N y) p) ∈ theory M x)
    (rows : ∀ i : PTm 1, lt i N ∈ theory M x →
      gradedEquations p V D I G (inst2 f i y) ∈ theory M x) :
    gradedEquations p V D I G z ∈ theory M x := by
  have all : gradedSummands f p V D I G N y ∈ theory M x := by
    unfold gradedSummands
    rw [all_iff gen]
    simp only [Fm.subst_imp,subst_lt,subst_gradedEquations,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro i hi
    exact rows i hi
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hI (prepend eq (prepend all nil)))
  exact close (maximal M x) ctx (sum_grade_prf f p V D I G z N y
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

#print axioms sum_grade_prf
#print axioms sum_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
