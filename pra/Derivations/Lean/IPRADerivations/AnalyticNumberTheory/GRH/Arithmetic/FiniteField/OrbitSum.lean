import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Geom
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Orders

/-! Sum truncated geometric series over a multiplicative
orbit. In the new column of the rectangle the exponents can
be interchanged by the field power rules. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowStep : PTm 8 :=
  plus (var 2) (var 3) (var 1)
    (geom (var 2) (var 3) (var 4) (walk (var 2) (var 3) (var 4) (var 5) (var 6) (var 0)) (var 7))

private def sixArgs (p d H g x i : PTm n) : Fin 6 → PTm n := Fin.cases p (five d H g x i)

def rectangle (p d H g x i k : PTm n) :=
  app (recDef (zero : PTm 6) rowStep) (Fin.cases k (sixArgs p d H g x i))

theorem subst_rectangle {r : ℕ} (σ : Fin n → PTm r) (p d H g x i k : PTm n) :
    Syn.subst σ (rectangle p d H g x i k) =
      rectangle (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H)
        (Syn.subst σ g) (Syn.subst σ x) (Syn.subst σ i) (Syn.subst σ k) := by
  simp only [rectangle,sixArgs,five,subst_counter_app,subst_counter_args]
  rfl

theorem no_rows (p d H g x i : PTm n) : Γ ⊢[PRAAx] rectangle p d H g x i zero ≐ zero := by
  simpa [rectangle] using rec_zero (Γ := Γ) (zero : PTm 6) rowStep (sixArgs p d H g x i)

theorem add_row (p d H g x i k : PTm n) :
    Γ ⊢[PRAAx] rectangle p d H g x i (succ k) ≐
      plus p d (rectangle p d H g x i k) (geom p d H (walk p d H g x k) i) := by
  have e := rec_succ (Γ := Γ) (zero : PTm 6) rowStep k (sixArgs p d H g x i)
  simp only [rowStep,subst_plus,subst_geom,subst_walk,Syn.subst_var] at e
  exact e

variable {p d H g x : PTm n}

theorem walk_power (h : Γ ⊢[PRAAx] valid p d H)
    (hg : Γ ⊢[PRAAx] lt g (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (j i : PTm n) :
    Γ ⊢[PRAAx] power p d H (walk p d H g x j) i ≐
      mul p d H (power p d H x i) (power p d H (power p d H g i) j) := by
  refine (power_product h hx (power_lt h g j) i).eqTrans ?_
  ipra_rw [← power_mul h hg j i,mul_comm j i,power_mul h hg i j] using [subst_mul,subst_power]

#print axioms add_row
#print axioms walk_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
