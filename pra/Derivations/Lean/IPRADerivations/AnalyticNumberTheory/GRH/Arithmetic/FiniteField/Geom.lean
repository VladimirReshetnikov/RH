import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.SumLaws
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Frobenius

/-! Geometric sums in the polynomial field. Appending the
last power and removing the first term give two recursions
for the same primitive recursive program. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def addPower : PTm 6 :=
  plus (var 2) (var 3) (var 1) (power (var 2) (var 3) (var 4) (var 5) (var 0))

def geom (p d H a k : PTm n) :=
  app (recDef (zero : PTm 4) addPower) (Fin.cases k (four p d H a))

theorem subst_geom {r : ℕ} (σ : Fin n → PTm r) (p d H a k : PTm n) :
    Syn.subst σ (geom p d H a k) =
      geom (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H) (Syn.subst σ a) (Syn.subst σ k) := by
  simp only [geom,four,three,subst_counter_app,subst_counter_args]

theorem geom_zero (p d H a : PTm n) : Γ ⊢[PRAAx] geom p d H a zero ≐ zero := by
  simpa [geom] using rec_zero (Γ := Γ) (zero : PTm 4) addPower (four p d H a)

theorem geom_succ (p d H a k : PTm n) :
    Γ ⊢[PRAAx] geom p d H a (succ k) ≐ plus p d (geom p d H a k) (power p d H a k) := by
  have e := rec_succ (Γ := Γ) (zero : PTm 4) addPower k (four p d H a)
  simp only [addPower,subst_plus,subst_power,Syn.subst_var] at e
  exact e

variable {p d H a : PTm n}

theorem geom_lt (h : Γ ⊢[PRAAx] valid p d H) (a k : PTm n) :
    Γ ⊢[PRAAx] lt (geom p d H a k) (pw p d) := by
  ipra_induct k using [subst_geom]
  · ipra_rw [geom_zero]
    exact zero_lt_pw (pos h) d
  · ipra_step [ih] with [h] using [subst_valid,subst_geom]
    ipra_rw [geom_succ]
    exact plus_lt h ih (power_lt h _ _)

theorem geom_one (h : Γ ⊢[PRAAx] valid p d H) (k : PTm n) :
    Γ ⊢[PRAAx] geom p d H one k ≐ rem k p := by
  ipra_induct k using [subst_geom]
  · exact (geom_zero _ _ _ _).eqTrans (rem_zero_left (pos h)).eqSymm
  · ipra_step [ih] with [h] using [subst_geom,subst_valid]
    ipra_rw [geom_succ,ih,one_power h] using [subst_plus]
    exact plus_one h _

theorem geom_head (h : Γ ⊢[PRAAx] valid p d H) (a k : PTm n) :
    Γ ⊢[PRAAx] geom p d H a (succ k) ≐ plus p d one (mul p d H a (geom p d H a k)) := by
  ipra_induct k using [subst_geom,subst_mul,subst_plus]
  · ipra_rw [geom_succ,geom_zero,initial,right_zero h,swap h zero one] using [subst_plus,subst_mul]
  · ipra_step [ih] with [h] using [subst_valid,subst_geom,subst_mul,subst_plus]
    refine (geom_succ _ _ _ _ _).eqTrans ?_
    ipra_rw [geom_succ,distribute h,advance,comm h (power _ _ _ _ _),← group h] using
      [subst_plus,subst_mul]
    ipra_rw [geom_succ] at ih using [subst_plus,subst_mul]
    ipra_rw [ih] using [subst_plus]

#print axioms geom_lt
#print axioms geom_one
#print axioms geom_head

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
