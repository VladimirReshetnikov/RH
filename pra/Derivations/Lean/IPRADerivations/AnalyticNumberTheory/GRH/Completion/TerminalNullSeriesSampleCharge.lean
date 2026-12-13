import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedNetwork

/-! Split one prime factor between the pairing and the grade. The
charge depends on the shared pairing alone, so all samples use the
same division even when a gamma numerator gains extra prime factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Valuation (val)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def residualCharge (p z : PTm n) := monus one (val p z)
ipra_subst residualCharge [FactorVector.subst_val]

def residualGrid (p Z N m : PTm 1) :=
  directionTable (residualCharge (twoShifts p) (tableItem (twoShifts Z) (var 0) (var 1))) m N (var 0)

theorem residual_grid_at {Δ : List (Fm PTm 1)} (p Z N m b z : PTm 1)
    (hb : Δ ⊢[PRAAx] lt b m) (hz : Δ ⊢[PRAAx] lt z (succ N)) :
    Δ ⊢[PRAAx] tableItem (residualGrid p Z N m) b z ≐ residualCharge p (tableItem Z b z) := by
  refine (direction_table_at _ _ _ _ _ _ hb hz).eqTrans ?_
  rw [inst3]
  simp only [subst_residualCharge,subst_tableItem,read_two_shifts,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem residual_grade (p V D I g z : PTm n) (h : Γ ⊢[PRAAx] oneBudget p V D I g z) :
    Γ ⊢[PRAAx] le g (V*I + V*D*residualCharge p z) := by
  have e := (eq_add_of_le h.andE₂.andE₁).eqTrans (add_comm _ _)
  have f := (Common.mul_one_right (V*D)).eqSymm.eqTrans
    ((congrMul (.eqRefl _) e).eqTrans (mul_add _ _ _))
  exact le_of_add_le_add_right
    (le_congr (.eqRefl _) ((congrAdd (.eqRefl (V*I)) f).eqTrans (add_assoc _ _ _).eqSymm) h.andE₂.andE₂)

theorem residual_value (p z : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] le (val p z) one) :
    Γ ⊢[PRAAx] val p (pw p (residualCharge p z) * z) ≐ one := by
  let c := residualCharge p z
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) c
  exact (ValuationMul.val_mul hp pos (Common.pos_of_one_le hz)).eqTrans
    ((congrAdd (RationalPrimeValuation.val_prime_power p c hp) (.eqRefl _)).eqTrans
      ((add_comm c (val p z)).eqTrans (eq_add_of_le h).eqSymm))

#print axioms residual_grid_at
#print axioms residual_grade
#print axioms residual_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
