import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.RowVariation
import IPRADerivations.Core.IntOrder

/-! # Variation of a row with bounded entries -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance
open LeanProofs.IPRA.IntOrder (selector subst_selector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bound (f : PTm 2) (d y K : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift d) ⟶
      le (inst2 f (var 0) (Syn.shift y)) (Syn.shift K))) :
    Γ ⊢[PRAAx] le (V f d y) (d * K) := by
  refine sum_le_uniform_bound (adB f (shiftBody f)) (.allImpI ?_)
  rw [inst2_adB,inst2_shiftBody]
  have high := h.allOpenAt (succ (var 0))
  simp only [Fm.subst_imp,subst_le,subst_inst2,Syn.subst_var,Syn.repl_zero,subst_repl_shift] at high
  exact absd_le (le_trans (h.allOpen.wk.impE (le_of_lt Prf.hyp0)) (le_add_left _ _))
    (le_trans (high.wk.impE Prf.hyp0) (le_add_left _ _))

theorem selector_bound (f : ZT 2) (d y : PTm n) :
    Γ ⊢[PRAAx] le (V (selector f) d y) d := by
  refine le_congr (.eqRefl _) (Common.mul_one_right d) (bound _ _ _ _ (.allImpI ?_))
  rw [inst2,subst_selector]
  simp only [selector,one,Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  exact Common.eqb_le_one _ _

#print axioms bound
#print axioms selector_bound

end LeanProofs.IPRA.Analysis.RowVariation
