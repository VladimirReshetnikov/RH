import IPRADerivations.AnalyticNumberTheory.Primes.Counting.PrimorialUpper

/-!
# Short-Interval Bounds for the Primorial `pri`

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` and
`Riemann/` (zero `GRH/` and zero `Riemann/` imports).

Proves the elementary interval growth and divisibility bounds for
`pri r = ∏_{p ≤ r, p prime} p`:
- `pri_succ_le`: `pri (succ r) ≤ pri r * succ r`
- `pri_add_le_mul_pow`: `pri (X + H) ≤ pri X * (X + H)^H` for all `X, H`.
- `pri_dvd_pri_add`: `pri X ∣ pri (X + H)` for all `X, H`.
- `pri_le_pri_add`: `pri X ≤ pri (X + H)` for all `X, H`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimorialInterval

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PrimorialUpper (pri pri_pos pri_succ pri_step_le congrPri)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One-step primorial growth: `pri (r + 1) ≤ pri r · (r + 1)` for every `r`. -/
theorem pri_succ_le (r : PTm n) :
    Γ ⊢[PRAAx] le (pri (succ r)) (pri r * succ r) :=
  pri_step_le r

private theorem pri_add_le_mul_pow₀ :
    ([] : List (Fm PTm 2)) ⊢[PRAAx]
      le (pri (var 1 + var 0)) (pri (var 1) * pw (var 1 + var 0) (var 0)) := by
  let X : PTm 2 := var 1
  let H : PTm 2 := var 0
  let φ : Fm PTm 2 := le (pri (X + H)) (pri X * pw (X + H) H)
  apply ind φ (le_QF _ _)
  · simp only [φ, X, H, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
    have h0 : ([] : List (Fm PTm 1)) ⊢[PRAAx] (var 0 : PTm 1) + zero ≐ var 0 := add_zero _
    have hpri := congrPri (Γ := ([] : List (Fm PTm 1))) h0
    have hp : ([] : List (Fm PTm 1)) ⊢[PRAAx]
        pri (var 0 : PTm 1) * pw ((var 0 : PTm 1) + zero) zero ≐ pri (var 0 : PTm 1) :=
      (congrMul (.eqRefl (pri (var 0 : PTm 1))) (pw_zero ((var 0 : PTm 1) + zero))).eqTrans
        (Common.mul_one_right _)
    exact le_congr hpri.eqSymm hp.eqSymm (le_refl (pri (var 0 : PTm 1)))
  · simp only [φ, X, H, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
    have ih : [φ] ⊢[PRAAx] le (pri (X + H)) (pri X * pw (X + H) H) := Prf.hyp0
    have hadd : [φ] ⊢[PRAAx] X + succ H ≐ succ (X + H) := add_succ X H
    have hstep : [φ] ⊢[PRAAx] le (pri (X + succ H)) (pri (X + H) * succ (X + H)) :=
      le_congr (congrPri hadd).eqSymm (.eqRefl _) (pri_succ_le (X + H))
    have hmul1 : [φ] ⊢[PRAAx] le (pri (X + H) * succ (X + H))
        ((pri X * pw (X + H) H) * (X + succ H)) :=
      le_congr (.eqRefl _) (congrMul (.eqRefl _) hadd.eqSymm) (mul_le_mul_right _ ih)
    have hbase : [φ] ⊢[PRAAx] le (pw (X + H) H) (pw (X + succ H) H) :=
      pw_le_pw H (le_congr (.eqRefl _) hadd.eqSymm (le_succ_self (X + H)))
    have hmul2 : [φ] ⊢[PRAAx] le ((pri X * pw (X + H) H) * (X + succ H))
        (pri X * (pw (X + succ H) H * (X + succ H))) :=
      le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _)
        (mul_le_mul_left (pri X) (mul_le_mul_right (X + succ H) hbase))
    exact le_trans (le_trans hstep hmul1)
      (le_congr (.eqRefl _) (congrMul (.eqRefl (pri X)) (pw_succ (X + succ H) H).eqSymm) hmul2)

/-- Elementary short-interval primorial bound:
`pri (X + H) ≤ pri X · (X + H)^H` for all `X, H`. -/
theorem pri_add_le_mul_pow (X H : PTm n) :
    Γ ⊢[PRAAx] le (pri (X + H)) (pri X * pw (X + H) H) := by
  let σ : Fin 2 → PTm n := ![H, X]
  have h := pri_add_le_mul_pow₀.subst σ
  simp only [List.map_nil, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, σ] at h
  exact h.ofNil

private theorem pri_dvd_pri_add₀ :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] dvd (pri (var 1)) (pri (var 1 + var 0)) := by
  let X : PTm 2 := var 1
  let H : PTm 2 := var 0
  let φ : Fm PTm 2 := dvd (pri X) (pri (X + H))
  apply ind φ (by simp only [φ, dvd]; trivial)
  · simp only [φ, X, H, dvd, Fm.subst_eq, subst_ap2, PTm.subst_add,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
    exact dvd_congr (congrPri (Γ := ([] : List (Fm PTm 1))) (add_zero (var 0 : PTm 1))).eqSymm
      (dvd_refl (pri (var 0 : PTm 1)))
  · simp only [φ, X, H, dvd, Fm.subst_eq, subst_ap2, PTm.subst_add,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
    have ih : [φ] ⊢[PRAAx] dvd (pri X) (pri (X + H)) := Prf.hyp0
    have hstep : [φ] ⊢[PRAAx]
        pri (X + succ H) ≐ pri (X + H) * pw (succ (X + H)) (Valuation.isP (succ (X + H)) * one) :=
      (congrPri (add_succ X H)).eqTrans (pri_succ (X + H))
    exact dvd_congr hstep.eqSymm (dvd_trans_all ih (dvd_of_multiple (.eqRefl _)))

/-- `pri X ∣ pri (X + H)` for all `X, H`. -/
theorem pri_dvd_pri_add (X H : PTm n) :
    Γ ⊢[PRAAx] dvd (pri X) (pri (X + H)) := by
  let σ : Fin 2 → PTm n := ![H, X]
  have h := pri_dvd_pri_add₀.subst σ
  simp only [List.map_nil, dvd, Fm.subst_eq, subst_ap2, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, σ] at h
  exact h.ofNil

/-- `pri X ≤ pri (X + H)` for all `X, H`. -/
theorem pri_le_pri_add (X H : PTm n) :
    Γ ⊢[PRAAx] le (pri X) (pri (X + H)) :=
  dvd_le_of_pos (pri_dvd_pri_add X H) (pri_pos (X + H))

end LeanProofs.IPRA.AnalyticNumberTheory.PrimorialInterval
