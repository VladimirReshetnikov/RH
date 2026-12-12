import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Horner
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRotation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Constants
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.BinomialStep

/-! Evaluate arbitrary base-p words at a field point. Keep the
input length L distinct from the degree d of the field so that
both a monic of degree d and its lower d digits can be read. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def digitStep : PTm 8 :=
  plus (var 3) (var 4) (mul (var 3) (var 4) (var 5) (var 1) (var 6))
    (coef (var 3) (var 7) (monus (var 2) (succ (var 0))))

def scan (p d H x u L k : PTm n) :=
  app (recDef (zero : PTm 6) digitStep) (Fin.cases k (Fin.cases L (five p d H x u)))

ipra_subst scan [five,subst_counter_app,subst_counter_args]

def read (p d H x u : PTm n) := scan p d H x u d d
ipra_subst read [subst_scan]

theorem start (p d H x u L : PTm n) : Γ ⊢[PRAAx] scan p d H x u L zero ≐ zero := by
  simpa [scan] using rec_zero (Γ := Γ) (zero : PTm 6) digitStep (Fin.cases L (five p d H x u))

theorem next_digit (p d H x u L k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x u L (succ k) ≐
      plus p d (mul p d H (scan p d H x u L k) x) (coef p u (monus L (succ k))) := by
  have t := rec_succ (Γ := Γ) (zero : PTm 6) digitStep k (Fin.cases L (five p d H x u))
  simp only [digitStep,subst_plus,subst_mul,subst_coef,PTm.subst_monus,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var] at t
  exact t

variable {p d H x u v w k L : PTm n}

theorem scan_lt (h : Γ ⊢[PRAAx] valid p d H) (x u L k : PTm n) :
    Γ ⊢[PRAAx] lt (scan p d H x u L k) (pw p d) := by
  ipra_cases (zero_or_succ k) as [z,s] with [h]
  · ipra_rw [z,start] using [subst_scan]
    exact zero_lt_pw (pos h) _
  · ipra_rw [s,next_digit] using [subst_scan]
    exact plus_lt h (bound h _ _) (lt_of_lt_of_le (coef_lt _ _ _ (pos h)) (le_base_pw h.andE₂.andE₁))

theorem prepend (h : Γ ⊢[PRAAx] valid p d H) (x u L : PTm n) :
    Γ ⊢[PRAAx] scan p d H x u (succ L) one ≐ coef p u L := by
  refine (next_digit _ _ _ _ _ _ zero).eqTrans ?_
  ipra_rw [start,comm h zero,right_zero h,succ_monus_succ,monus_zero] using [subst_plus,subst_mul,subst_coef]
  exact zero_plus h (lt_of_lt_of_le (coef_lt _ _ _ (pos h)) (le_base_pw h.andE₂.andE₁))

#print axioms next_digit
#print axioms scan_lt
#print axioms prepend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
