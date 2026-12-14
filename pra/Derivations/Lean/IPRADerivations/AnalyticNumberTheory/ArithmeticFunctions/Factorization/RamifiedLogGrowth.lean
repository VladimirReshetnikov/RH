import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LogWeightValuation

/-! # Growth estimates for ramified logarithmic denominators

Put P = p − 1 and suppose p ≥ 3. A valuation e ≥ 3 of either
1 + rP or 2 + ℓP costs at least 4e steps in its index. For the
second denominator the same holds at e = 2, since it cannot equal p². -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.LogWeight

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open Valuation (val)
open ValuationMul (p_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cubic_base (p : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (two + (two+two) * succ two * pred p) (pw p (succ two)) := by
  let b := monus p (succ two)
  have ep : Γ ⊢[PRAAx] p ≐ succ (two + b) := (eq_add_of_le h3).eqTrans (by ipra_ring)
  have ed := succ_inj ((p_pos (le_of_lt h3)).eqSymm.eqTrans ep)
  ipra_rw [pw_succ,Common.pw_two,ed,ep]
  ipra_le!

private theorem growth (p t : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (two + (two+two) * succ (succ (succ t)) * pred p)
      (pw p (succ (succ (succ t)))) := by
  ipra_induct t using [pw]
  · exact cubic_base p h3
  · ipra_step [ih] with [h3] using [pw]
    ipra_scope b sh Δ shifting [p]
    refine le_trans ?_ (le_congr (.eqRefl _) (pw_succ p' (succ (succ (succ b)))).eqSymm
      (Common.mul_le_mul ih h3))
    ipra_le!

private theorem period_pos (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (pred p) := by
  ipra_le! with [p_pos hp,hp]

private theorem cost (p e t : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (he : Γ ⊢[PRAAx] le (succ two) e)
    (h : Γ ⊢[PRAAx] le (pw p e) (two + t * pred p)) :
    Γ ⊢[PRAAx] le ((two+two)*e) t := by
  let b := monus e (succ two)
  have ee : Γ ⊢[PRAAx] e ≐ succ (succ (succ b)) := (eq_add_of_le he).eqTrans (by ipra_ring)
  ipra_rw [ee] at h using [pw]
  ipra_rw [ee]
  have hp := le_of_lt h3
  have hd := period_pos p hp
  apply Common.mul_cancel_le hd
  ipra_le! with [le_trans (growth _ _ h3) h]

private theorem square_period (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] pw p two ≐ one + succ p * pred p := by
  refine (Common.pw_two _).eqTrans ?_
  ipra_lc Groth.ι (Q.mk Γ (succ p)) * natEq (p_pos hp)

private theorem square_gap (p t : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (eq : Γ ⊢[PRAAx] two + t * pred p ≐ pw p two) (φ : Fm PTm n) :
    Γ ⊢[PRAAx] φ := by
  have hp := le_of_lt h3
  have h := eq.eqTrans (square_period p hp)
  ipra_cases (lt_or_le p t) as [hi,lo] with [h,hp,h3]
  · refine le_lt_absurd _ (mul_le_mul_right (pred p) hi) ?_
    ipra_le! with [h]
  · refine le_lt_absurd _ (mul_le_mul_right (pred p) lo) ?_
    ipra_le! with [h,h3,p_pos hp]

private theorem raw_val_le (p x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] le one x) : Γ ⊢[PRAAx] le (pw p (val p x)) x :=
  dvd_le' (Valuation.pw_val_pos hp) Valuation.val_dvd (Common.pos_of_one_le hx)

theorem ramified_outer_high (p l : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hv : Γ ⊢[PRAAx] le two (val p (two + l * pred p))) :
    Γ ⊢[PRAAx] le ((two+two)*val p (two + l * pred p)) l := by
  let j := two + l * pred p
  have hp := le_of_lt h3
  have hj : Γ ⊢[PRAAx] le one j := le_trans Common.one_le_two (le_add_right _ _)
  ipra_cases (lt_or_eq_of_le hv) as [hi,eq] with [h3,hp,hj]
  · exact cost _ _ _ h3 hi (raw_val_le p _ hp hj)
  have pos := Common.one_le_of_pos (Valuation.cof_eq_succ_pred hp (Common.pos_of_one_le hj))
  have e := (Valuation.cof_eq (m := j) hp).eqTrans
    (congrMul (congrAp2 powF eq.eqSymm (.eqRefl p)) (.eqRefl _))
  ipra_cases (lt_or_eq_of_le pos) as [more,once] with [h3,hp,e,eq]
  · have h := le_congr (.eqRefl _) e.eqSymm (mul_le_mul_left _ more)
    have f := congrMul (square_period _ hp) (.eqRefl two)
    have g := mul_le_mul_right (pred p) (Common.succ_le_succ h3)
    have hd := period_pos p hp
    ipra_rw [eq.eqSymm]
    apply Common.mul_cancel_le hd
    unfold j at h
    ipra_le! with [le_congr f (.eqRefl _) h,g]
  · exact square_gap p l h3 (e.eqTrans ((congrMul (.eqRefl _) once.eqSymm).eqTrans
      (by ipra_ring))) _

theorem ramified_inner_high (p r : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hu : Γ ⊢[PRAAx] le (succ two) (val p (one + r * pred p))) :
    Γ ⊢[PRAAx] le ((two+two)*val p (one + r * pred p)) r :=
  cost _ _ _ h3 hu (le_trans (raw_val_le p _ (le_of_lt h3) (le_add_right _ _))
    (add_le_add_right _ Common.one_le_two))

theorem ramified_inner_strong (p r : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hr : Γ ⊢[PRAAx] le two r) :
    Γ ⊢[PRAAx] le (two*val p (one + r * pred p)) r := by
  let k := one + r * pred p
  have hp := le_of_lt h3
  ipra_cases (lt_or_le two (val p k)) as [hi,lo] with [h3,hp,hr]
  · ipra_le! with [ramified_inner_high p r h3 hi]
  ipra_cases (lt_or_eq_of_le lo) as [tiny,eq] with [h3,hp,hr]
  · ipra_le! with [tiny,hr]
  have h := le_congr ((congrAp2 powF eq (.eqRefl p)).eqTrans (square_period p hp))
    (.eqRefl _) (raw_val_le p k hp (le_add_right _ _))
  have hd := period_pos p hp
  have g := mul_le_mul_right (pred p) (Common.succ_le_succ h3)
  ipra_rw [eq]
  apply Common.mul_cancel_le hd
  unfold k at h
  ipra_le! with [h,g]

theorem ramified_inner_zero (p r : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] r ≐ zero) :
    Γ ⊢[PRAAx] val p (one + r * pred p) ≐ zero := by
  refine (ValuationMul.val_congr _ ?_).eqTrans (WeightedMangoldt.val_pw zero hp)
  ipra_rw [hr,pw_zero]
  ipra_ring

theorem ramified_inner_val (p r : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (two*val p (one + r * pred p)) (succ r) := by
  have hp := le_of_lt h3
  ipra_cases (lt_or_le one r) as [hi,lo] with [h3,hp]
  · exact le_trans (ramified_inner_strong p r h3 hi) (le_succ_self _)
  ipra_cases (lt_or_eq_of_le lo) as [z,eq] with [hp]
  · have hzero := le_antisymm (Common.le_of_lt_succ z) (zero_le r)
    ipra_le! with [ramified_inner_zero p _ hp hzero]
  · have e : ((r ≐ one) :: le r one :: Γ) ⊢[PRAAx] one + r * pred p ≐ pw p one := by
      ipra_rw [eq,Common.pw_one]
      exact (by ipra_ring : ((r ≐ one) :: le r one :: Γ) ⊢[PRAAx]
        one + one * pred p ≐ succ (pred p)).eqTrans (p_pos hp).eqSymm
    have v := (ValuationMul.val_congr _ e).eqTrans (WeightedMangoldt.val_pw one hp)
    ipra_le! with [v,eq]

#print axioms ramified_inner_val
#print axioms ramified_inner_strong
#print axioms ramified_inner_high
#print axioms ramified_inner_zero
#print axioms ramified_outer_high
end LeanProofs.IPRA.AnalyticNumberTheory.LogWeight
