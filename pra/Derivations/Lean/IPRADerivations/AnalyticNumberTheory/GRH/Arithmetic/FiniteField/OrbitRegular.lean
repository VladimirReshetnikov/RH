import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitGenerator
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitPowers

/-! Detect distinct nonzero powers of the class of X by
evaluating in the known field. Regularity here does not require
any cancellation axiom in the candidate quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realization (p d H w x : PTm n) :=
  valid p d H ⋏ lt w (pw p d) ⋏ generator p d H x ⋏ horner p d H w x d ≐ zero
ipra_subst realization [subst_valid,subst_generator,subst_horner]

variable {p d H w x i j : PTm n}

theorem evaluate_power (h : Γ ⊢[PRAAx] realization p d H w x) (i : PTm n) :
    Γ ⊢[PRAAx] read p d H x (residue p d w i) ≐ power p d H x i :=
  powers h.andE₁ h.andE₂.andE₂.andE₁.andE₁.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₂ i

theorem regular (h : Γ ⊢[PRAAx] realization p d H w x) (i : PTm n) :
    Γ ⊢[PRAAx] member p d (residue p d w i) := by
  refine .andI (Annihilator.pow_bound (quotient h.andE₁ h.andE₂.andE₁) _ _) ?_
  have e := evaluate_power h i
  have t := (power_mem h.andE₁ h.andE₂.andE₂.andE₁.andE₁ i).andE₂
  ipra_enter [z] with [h,e,t] using [subst_realization,subst_read,subst_residue,subst_power]
  ipra_rw [z,read_const h.andE₁ _ (pos h.andE₁)] at e using [subst_read]
  exact t.impE e.eqSymm

theorem distinct (h : Γ ⊢[PRAAx] realization p d H w x)
    (hi : Γ ⊢[PRAAx] lt i (size p d)) (hj : Γ ⊢[PRAAx] lt j (size p d))
    (e : Γ ⊢[PRAAx] residue p d w i ≐ residue p d w j) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine injective h.andE₁ h.andE₂.andE₂.andE₁ hi hj ((evaluate_power h i).eqSymm.eqTrans ?_)
  ipra_rw [e] using [subst_read]
  exact evaluate_power h j

#print axioms evaluate_power
#print axioms regular
#print axioms distinct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
