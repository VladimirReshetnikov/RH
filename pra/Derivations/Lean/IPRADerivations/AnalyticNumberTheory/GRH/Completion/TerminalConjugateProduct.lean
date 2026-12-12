import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConjugateFactor

/-! The primitive recursive product of the linear factors of all
charged conjugates. Preserve integrality coefficient by coefficient
at every prefix, with the top term discarded at degree m. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalConjugateProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix)
open RationalMonicPlaceIntegralCertificate (denominatorSyntax)
open TerminalConjugateFactor (start step first advance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (T K m : PTm n) := pairT T (pairT K m)
private def base : PTm 1 := start (fstT (sndT (var 0))) (sndT (sndT (var 0)))
private def next : PTm 3 := step (entry (fstT (var 2)) (var 0)) (var 1)
  (fstT (sndT (var 2))) (sndT (sndT (var 2)))
def stage (T K m t : PTm n) := ap2 (rec2 base next) t (data T K m)
def family (p W K m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  integralMatrix (Syn.shift p) (entry (Syn.shift W) (var 0)) (Syn.shift K))

ipra_subst data
ipra_subst stage
ipra_subst family [Syn.subst_shift,Syn.shift_subst,subst_integralMatrix]

theorem zero_stage (T K m : PTm n) : Γ ⊢[PRAAx] stage T K m zero ≐ start K m := by
  refine (rec2_zero base next (data T K m)).eqTrans ?_
  ipra_eval [base,data]

theorem succ_stage (T K m t : PTm n) :
    Γ ⊢[PRAAx] stage T K m (succ t) ≐ step (entry T t) (stage T K m t) K m := by
  refine (rec2_succ base next t (data T K m)).eqTrans ?_
  ipra_eval [next,data,stage]

theorem at_index (p W K m j : PTm n) (h : Γ ⊢[PRAAx] family p W K m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integralMatrix p (entry W j) K := by
  ipra_elim h at j with [hj] using [family,subst_integralMatrix]

private theorem lower (j m : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lt (pred j) m := by
  ipra_cases (zero_or_succ j) as [hz,hs] with [hj]
  · ipra_rw [hz] at hj
    ipra_rw [hz,pred_zero]
    exact hj
  · exact lt_of_lt_of_le (Common.pred_lt hs) (le_of_lt hj)

theorem step_integral (p R W K m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] integralMatrix p R K) (hw : Γ ⊢[PRAAx] family p W K m) :
    Γ ⊢[PRAAx] family p (step R W K m) K m := by
  unfold family
  ipra_enter [hj] with [hp,hr,hw] using [Fermat.subst_prime,subst_integralMatrix]
  exact advance _ _ _ _ _ _ hp hj hr (at_index _ _ _ _ _ hw (lower _ _ hj)) (at_index _ _ _ _ _ hw hj)

def law (p T K m t : PTm n) := le t m ⟶ family p (stage T K m t) K m
private def schema (p T K m t : PTm n) : BFm n := .imp (.le t m) (.all m
  (denominatorSyntax (Syn.shift p) (entry (Syn.shift (stage T K m t)) (var 0)) (Syn.shift K)))
private theorem schema_eq (p T K m t : PTm n) : formula (schema p T K m t) = law p T K m t := rfl
ipra_subst law

theorem integral (p T K m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] family p T K m) :
    Γ ⊢[PRAAx] family p (stage T K m m) K m := by
  let S := schema (Syn.shift p) (Syn.shift T) (Syn.shift K) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,schema_eq,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold law
      ipra_rw [zero_stage T K m]
      unfold family
      ipra_enter [_h,hj] with [hp] using [Fermat.subst_prime,subst_integralMatrix]
      exact first _ _ _ _ hp hj
    · simp only [S,schema_eq,subst_law,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,ht] using [Fermat.subst_prime]
      unfold law
      ipra_enter [hj] with [hp,ht,ih]
      ipra_scope t sh Δ shifting [p,T,K,m]
      ipra_rw [succ_stage T' K' m' t]
      exact step_integral _ _ _ _ _ hp (at_index _ _ _ _ _ ht hj) (ih.impE (le_of_lt hj))
  ipra_elim all at m with [le_refl m] using [S,schema_eq,law]

#print axioms integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalConjugateProduct
