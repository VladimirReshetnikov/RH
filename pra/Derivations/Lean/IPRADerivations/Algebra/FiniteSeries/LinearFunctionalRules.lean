import IPRADerivations.Algebra.FiniteSeries.FourierRankObstruction
import IPRADerivations.Core.SpecializeTactic

/-! # Evaluating a modular linear functional on sums and products by scalars -/

set_option autoImplicit false
set_option maxRecDepth 7400
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

private theorem fin1_eq {k : ℕ} : (1 : Fin (k + 2)) = Fin.succ 0 := rfl

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {q D x : PTm n}

theorem linear_functional_add (h : Γ ⊢[PRAAx] linearFunctionalModP f q D x) (U V : PTm n) :
    Γ ⊢[PRAAx] rem (inst2 f (coeffAdd q D U V) x) q ≐ rem (inst2 f U x + inst2 f V x) q := by
  have e := (h.andE₂.andE₁.allE U).allE V
  simp only [Fm.subst_eq,subst_ap2,subst_inst2,subst_coeffAdd,PTm.subst_add,
    Syn.subst_var,fin1_eq,up_zero,up_succ,Syn.inst_zero,Syn.subst_inst_shift,Syn.subst_up_shift] at e
  exact e

theorem linear_functional_scale (h : Γ ⊢[PRAAx] linearFunctionalModP f q D x) (a V : PTm n) :
    Γ ⊢[PRAAx] rem (inst2 f (coeffScale q D a V) x) q ≐ rem (a * inst2 f V x) q := by
  have e := (h.andE₂.andE₂.allE a).allE V
  simp only [Fm.subst_eq,subst_ap2,subst_inst2,subst_coeffScale,PTm.subst_mul,
    Syn.subst_var,fin1_eq,up_zero,up_succ,Syn.inst_zero,Syn.subst_inst_shift,Syn.subst_up_shift] at e
  exact e

#print axioms linear_functional_add
#print axioms linear_functional_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
