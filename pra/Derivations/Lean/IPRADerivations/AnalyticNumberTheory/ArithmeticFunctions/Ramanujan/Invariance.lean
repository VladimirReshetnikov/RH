import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Trace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderPower

/-! # Ramanujan sums on unit and Frobenius orbits

Multiplication by a unit preserves every divisibility test in a
divisor column. In particular the arithmetic sums are constant on
exponent orbits under Frobenius modulo p^n−1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P F a p N : PTm n}

theorem amount_unit (k : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hf : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] dvd F P) (ha : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] amount F (rem (a*k) P) ≐ amount F k := by
  have pos := Common.pos_of_one_le hf
  have eq := Division.rem_rem_of_mul (x := a*k) pos (Common.pos_of_one_le hp) (eq_of_dvd' pos hd)
  have cop := coprime_dvd_left pos hd ha
  unfold amount
  refine congrMul (.eqRefl _) ((Common.congrEqb eq (.eqRefl _)).eqTrans ?_)
  ipra_cases (eq_or_ne (rem k F) zero) as [div,no] with [pos,cop]
  · exact (eqb_of_eq (dvd_congr (mul_comm _ _) (dvd_mul' pos a div))).eqTrans (eqb_of_eq div).eqSymm
  exact (eqb_of_ne (.impI (no.wk.impE (gauss pos.wk cop.wk .hyp0)))).eqTrans (eqb_of_ne no).eqSymm

theorem term_unit (side : Bool) (d k : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] contribution side P (rem (a*k) P) d ≐ contribution side P k d := by
  unfold contribution
  ipra_cases (zero_or_succ d) as [z,pos] with [hp,ha]
  · ipra_rw! [coefficient_zero_index side P d z]
  ipra_cases (eq_or_ne (rem P d) zero) as [div,no] with [hp,ha,pos]
  · have h := fitting_divisor P d hp (Common.one_le_of_pos pos) div
    have hd := dvd_of_eq' (Common.pos_of_one_le h.andE₁) (h.andE₂.andE₂.eqTrans (mul_comm _ _))
    exact congrMul (.eqRefl _) (amount_unit _ hp h.andE₁ hd ha)
  ipra_rw! [coefficient_nondivisor side P d no]

theorem part_unit (side : Bool) (k : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] part side P (rem (a*k) P) ≐ part side P k := by
  unfold part
  apply sum_congr_bounded
  ipra_enter [_hd] with [hp]
  exact (part_at _ _ _ _).eqTrans ((term_unit _ _ _ hp (Gcd.shift_coprime ha).wk).eqTrans (part_at _ _ _ _).eqSymm)

theorem signed_unit (k : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (signed P (rem (a*k) P)) (signed P k) :=
  congrAdd (part_unit true k hp ha) (part_unit false k hp ha).eqSymm

theorem signed_frobenius (i k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    let L := monus (pw p N) one
    Γ ⊢[PRAAx] ZT.eq (signed L (rem (pw p i*k) L)) (signed L k) := by
  have h := Common.pos_of_one_le hn
  have pos := OrderPower.N_ge_one hp h
  exact signed_unit _ (Common.one_le_of_pos pos)
    (Totient.coprime_pow pos (gcd_comm_one pos (OrderPower.gcd_A_N hp h)) i)

#print axioms signed_frobenius

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
