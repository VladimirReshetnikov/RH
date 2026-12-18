import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovRetreat
import IPRADerivations.Foundations.GcdSubstitution

/-! The upper end of the chain has no extra coordinates.
If two successive iterates vanish from t+1 upwards, the
first vanishes from t upwards, including at the middle cut. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_units {m : ℕ} (σ : Fin n → PTm m) (d : PTm 2) (p L z : PTm n) :
    (units d p L z).subst σ = units d (Syn.subst σ p) (Syn.subst σ L) (Syn.subst σ z) := by
  simp only [units,Fm.subst_all,Fm.subst_imp,subst_lt,Fm.subst_eq,subst_gcd,
    subst_inst2,Syn.subst_var,Syn.up_zero,Syn.up_succ,Syn.subst_shift,Syn.shift_subst,one,PTm.subst_succ,PTm.subst_zero]

theorem unit_at (d : PTm 2) (p L z t : PTm n)
    (u : Γ ⊢[PRAAx] units d p L z) (ht : Γ ⊢[PRAAx] lt t L) :
    Γ ⊢[PRAAx] gcd (inst2 d t z) p ≐ one := by
  refine Prf.impE ?_ ht
  simpa only [units,Fm.subst_imp,subst_lt,Fm.subst_eq,subst_gcd,subst_inst2,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,one,PTm.subst_succ,PTm.subst_zero] using Prf.allE t u

theorem flag_at (X : PTm 3) (h d : PTm 2) (p N L z t : PTm n)
    (a : Γ ⊢[PRAAx] flag X h d p N L z) (ht : Γ ⊢[PRAAx] lt t L) :
    Γ ⊢[PRAAx] inst2 h t z ≐ t ⋏ cutAt X h d p N z t := by
  ipra_elim a at t with [ht] using [flag,subst_cutAt]

theorem level_at (X : PTm 3) (h d : PTm 2) (p N L z t : PTm n)
    (a : Γ ⊢[PRAAx] flag X h d p N L z) (l : Γ ⊢[PRAAx] inst2 h L z ≐ L)
    (ht : Γ ⊢[PRAAx] le t L) : Γ ⊢[PRAAx] inst2 h t z ≐ t := by
  ipra_cases (lt_or_eq_of_le ht) as [early,last] with [a,l]
  · exact (flag_at _ _ _ _ _ _ _ _ a early).andE₁
  · ipra_rw [last] using [subst_inst2]
    exact l

theorem extend_clear (v : PTm 2) (p L t y : PTm n)
    (a : Γ ⊢[PRAAx] clearFrom v p L (succ t) y)
    (b : Γ ⊢[PRAAx] rem (inst2 v t y) p ≐ zero) :
    Γ ⊢[PRAAx] clearFrom v p L t y := by
  unfold clearFrom
  ipra_enter [hi,lo] with [a,b] using [subst_clearFrom]
  ipra_cases (lt_or_eq_of_le lo) as [later,hit] with [a,b,hi]
  · exact cleared _ _ _ _ _ _ a later (Order.le_of_lt_succ hi)
  · ipra_rw [← hit] using [subst_inst2]
    exact b

theorem descend (X : PTm 3) (v h d : PTm 2) (p N L r z t y f : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] flag X h d p N L z) (l : Γ ⊢[PRAAx] inst2 h L z ≐ L)
    (u : Γ ⊢[PRAAx] units d p L z) (top : Γ ⊢[PRAAx] topLevels h N L r z)
    (hr : Γ ⊢[PRAAx] le r t) (ht : Γ ⊢[PRAAx] lt t L)
    (step : Γ ⊢[PRAAx] rightStep X v p N z y f)
    (b : Γ ⊢[PRAAx] clearFrom v p L (succ t) y)
    (c : Γ ⊢[PRAAx] clearFrom v p L (succ t) f) :
    Γ ⊢[PRAAx] clearFrom v p L t y :=
  extend_clear _ _ _ _ _ b (back_one X v h d p N z t y f hp (lt_of_le_of_lt ht hn)
    (flag_at _ _ _ _ _ _ _ _ a ht) (level_at _ _ _ _ _ _ _ _ a l ht)
    (unit_at _ _ _ _ _ u ht) (below_cut _ _ _ _ _ _ _ _ _ top hr b) step
    (cleared _ _ _ _ _ _ c (le_refl _) ht))

#print axioms descend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
