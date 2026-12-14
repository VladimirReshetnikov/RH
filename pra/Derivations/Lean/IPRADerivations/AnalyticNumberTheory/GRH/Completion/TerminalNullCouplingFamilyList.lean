import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstEvaluation

/-! Concatenate equal-width sparse lists in block order. A lookup at
a valid position uses the quotient and remainder of its address. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flattenBody (f : PTm 2) : PTm 2 :=
  let W := fstT (var 1)
  term (inst2 f (quo (var 0) W) (sndT (var 1))) (rem (var 0) W)

def flatten (f : PTm 2) (L W x : PTm n) := make (flattenBody f) (W*L) (pairT W x)
ipra_subst flatten [subst_make]

theorem flatten_count (f : PTm 2) (L W x : PTm n) :
    Γ ⊢[PRAAx] count (flatten f L W x) ≐ W*L :=
  count_make _ _ _

theorem flatten_term (f : PTm 2) (L W x a j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a L) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] term (flatten f L W x) (a*W+j) ≐ term (inst2 f a x) j := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have split := div_mod_unique_at pos (congrAdd (mul_comm a W) (.eqRefl j)) hj
  have bound := lt_congr (.eqRefl _) (mul_comm L W) (Order.mul_add_lt_mul ha hj)
  refine (term_make (flattenBody f) _ _ _ bound).eqTrans ?_
  rw [inst2]
  simp only [flattenBody,subst_term,subst_inst2,quo,rem,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_term,subst_inst2]
  ipra_rw [split.andE₁,split.andE₂] using [subst_term,subst_inst2]

theorem flatten_exponent (f : PTm 2) (L W x a j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a L) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] exponent (flatten f L W x) (a*W+j) ≐ exponent (inst2 f a x) j :=
  congrFst (flatten_term f L W x a j ha hj)

theorem flatten_vector (f : PTm 2) (L W x a j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a L) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] vector (flatten f L W x) (a*W+j) ≐ vector (inst2 f a x) j :=
  congrSnd (flatten_term f L W x a j ha hj)

#print axioms flatten_count
#print axioms flatten_term
#print axioms flatten_exponent
#print axioms flatten_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
