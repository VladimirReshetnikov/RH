import IPRADerivations.Core.Gcd

/-! Indicators for units and for the residue class of one.
Reducing both sides of the second test also handles modulus one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResidueMasks

open_ipra

variable {n : ℕ}

def unitMask (Q τ : PTm n) := eqb (gcd τ Q) one

def classOneMask (q τ : PTm n) := eqb (rem τ q) (rem one q)

ipra_subst unitMask [↓Gcd.subst_gcd]
ipra_subst classOneMask [rem,subst_ap2]

def unitRows (q Q : PTm n) : Fm PTm n :=
  .all ((rem (var 0) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶ gcd (var 0) (Syn.shift Q) ≐ one)

theorem subst_unitRows {m : ℕ} (σ : Fin n → PTm m) (q Q : PTm n) :
    (unitRows q Q).subst σ = unitRows (Syn.subst σ q) (Syn.subst σ Q) := by
  simp only [unitRows,Fm.subst_all,Fm.subst_imp,Fm.subst_eq,Syn.subst_shift,Syn.shift_subst,
    Gcd.subst_gcd,rem,subst_ap2,Syn.subst_var,Syn.up_zero,one,PTm.subst_succ,PTm.subst_zero]
  rfl

variable {Γ : List (Fm PTm n)}

theorem shift_unit_lift (q Q j : PTm n) (h : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx] (rem (Syn.shift j) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶
      gcd (Syn.shift j) (Syn.shift Q) ≐ one := by
  simpa only [Fm.shift,Syn.shift,Fm.subst_imp,Fm.subst_eq,rem,subst_ap2,Gcd.subst_gcd,
    one,PTm.subst_succ,PTm.subst_zero] using h.shift

#print axioms subst_unitRows
#print axioms shift_unit_lift
#print axioms subst_unitMask
#print axioms subst_classOneMask

end LeanProofs.IPRA.AnalyticNumberTheory.ResidueMasks
