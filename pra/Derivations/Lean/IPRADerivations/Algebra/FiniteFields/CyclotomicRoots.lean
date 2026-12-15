import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.PowerReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Fermat

/-!
# Cyclotomic roots and Frobenius powers over `F_p`

General finite-field theorems for `cyc p j = X^j − 1` and roots of unity in
`F_p[X]/(X^e + a)` (`WordField`):

* `power_of_rmod`, `rmod_of_power`: `rmod(X^j − 1) = 0` iff `x^j = 1` for `x = Annihilator.point p e a`.
* `member_of_root`: any root of `X^j − 1` (`j ≥ 1`) is a unit (`WordField.member`).
* `frobenius_iter`: iterated Frobenius `x^(p^(e c)) = x`.
* `power_pred_pw`: for a unit `x` and `k = e c`, `x^(p^k − 1) = 1`.
* `power_comb`, `power_gcd`: `x^A = 1` and `x^B = 1` imply `x^(gcd A B) = 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H e a M j x : PTm n}

/-- The monic word of `X^j − 1`. -/
abbrev cyc (p j : PTm n) : PTm n := fullWord p j (monus p one)

theorem pred_lt_pw (hp2 : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] lt (monus p one) (pw p j) :=
  lt_of_lt_of_le (pred_word_lt (le_trans Common.one_le_two hp2)) (le_base_pw hj)

/-! ## Powers: congruences -/

theorem power_congr {i i' : PTm n} (h : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] power p d H x i ≐ power p d H x i' := by
  refine congrApp _ (fun idx => ?_)
  refine Fin.cases ?_ (fun _ => ?_) idx
  · exact h
  · exact .eqRefl _

theorem power_base_congr {y : PTm n} (i : PTm n) (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] power p d H x i ≐ power p d H y i := by
  refine congrApp _ (fun idx => ?_)
  refine Fin.cases (.eqRefl _) (fun l => ?_) idx
  fin_cases l <;> first | exact .eqRefl _ | exact h

theorem mul_congr_right {y y' : PTm n} (h : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] mul p d H x y ≐ mul p d H x y' :=
  rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) h)

/-! ## Modular reduction of `X^j − 1` and powers of the generator `X` -/

/-- `rmod(X^j − 1) = 0` gives `x^j = 1` for the class `x` of `X`. -/
theorem power_of_rmod (f : Γ ⊢[PRAAx] valid p e a) (hj : Γ ⊢[PRAAx] le one j)
    (eM : Γ ⊢[PRAAx] le e M) (hjM : Γ ⊢[PRAAx] le j M)
    (z : Γ ⊢[PRAAx] rmod p (width M) e a (cyc p j) ≐ zero) :
    Γ ⊢[PRAAx] power p e a (point p e a) j ≐ one := by
  have hp2 := base f
  have hp := pos f
  have w := f.andE₂.andE₂.andE₁
  have eN := le_trans eM (fits M)
  have u := (identity f).andE₁
  have hjN : Γ ⊢[PRAAx] lt j (width M) := lt_of_le_of_lt hjM (room M)
  refine (point_power f eM hjM).eqSymm.eqTrans ?_
  refine (rmod_congr_arg (cyclic_step hp2 hj hjN).eqSymm).eqTrans ?_
  have small := lt_of_lt_of_le u (pw_le_pw_exp hp eN)
  refine (red_add hp2 w eN (full_lt_width hp2 (pred_lt_pw hp2 hj) hjN) small).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) z (rmod_low hp2 w eN u)).eqTrans ?_
  exact (padd_comm _ _ hp _ _).eqTrans (padd_zero_right _ _ hp small)

/-- `x^j = 1` gives `rmod(X^j − 1) = 0`. -/
theorem rmod_of_power (f : Γ ⊢[PRAAx] valid p e a) (hj : Γ ⊢[PRAAx] le one j)
    (eM : Γ ⊢[PRAAx] le e M) (hjM : Γ ⊢[PRAAx] le j M)
    (hx : Γ ⊢[PRAAx] power p e a (point p e a) j ≐ one) :
    Γ ⊢[PRAAx] rmod p (width M) e a (cyc p j) ≐ zero := by
  have hp2 := base f
  have hp := pos f
  have w := f.andE₂.andE₂.andE₁
  have eN := le_trans eM (fits M)
  have hjN : Γ ⊢[PRAAx] lt j (width M) := lt_of_le_of_lt hjM (room M)
  have hb : Γ ⊢[PRAAx] rmod p (width M) e a (xw p j) ≐ one := (point_power f eM hjM).eqTrans hx
  have hpe : Γ ⊢[PRAAx] lt (monus p one) (pw p e) := pred_lt_pw hp2 f.andE₂.andE₁
  refine (rmod_congr_arg (cyc_word hp2 hj hjN)).eqTrans ?_
  refine (red_add hp2 w eN (full_lt_width hp2 (zero_lt_pw hp j) hjN)
    (lt_of_lt_of_le hpe (pw_le_pw_exp hp eN))).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) hb (rmod_low hp2 w eN hpe)).eqTrans ?_
  exact (padd_low_word hp hp2 (pred_word_lt hp) (le_trans hj (le_of_lt hjN))).eqTrans
    (rem_one_add_pred hp)

/-! ## Units of order dividing `p^k − 1` and gcd combination -/

/-- A root of `X^j − 1`, `j ≥ 1`, is nonzero. -/
theorem member_of_root (f : Γ ⊢[PRAAx] valid p e a) (hx : Γ ⊢[PRAAx] lt x (pw p e))
    (hj : Γ ⊢[PRAAx] le one j) (r : Γ ⊢[PRAAx] power p e a x j ≐ one) :
    Γ ⊢[PRAAx] member p e x := by
  refine .andI hx (.impI ?_)
  have hs : ((x ≐ zero) :: Γ) ⊢[PRAAx] power p e a x j ≐ zero :=
    (power_congr (Common.pos_of_one_le hj.wk)).eqTrans ((advance _ _ _ _ _).eqTrans
      ((mul_congr_right Prf.hyp0).eqTrans (right_zero f.wk _)))
  exact succ_ne_zero' _ (r.wk.eqSymm.eqTrans hs)

/-- Frobenius iterated: `x^{p^{e c}} = x`. -/
theorem frobenius_iter (f : Γ ⊢[PRAAx] valid p e a) (hx : Γ ⊢[PRAAx] lt x (pw p e)) (c : PTm n) :
    Γ ⊢[PRAAx] power p e a x (pw p (e * c)) ≐ x := by
  ipra_induct c using [subst_power]
  · exact (power_congr ((congrAp2 powF (mul_zero _) (.eqRefl _)).eqTrans (pw_zero _))).eqTrans
      (at_one f hx)
  · ipra_step [ih] with [f, hx] using [subst_power, subst_valid]
    refine (power_congr ((congrAp2 powF (mul_succ _ _) (.eqRefl _)).eqTrans (pw_add _ _ _))).eqTrans ?_
    refine (power_mul f hx _ _).eqTrans ?_
    exact (power_base_congr _ ih).eqTrans (fixed f hx)

private theorem eq_succ_monus {y : PTm n} (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] y ≐ succ (monus y one) :=
  (eq_add_of_le hy).eqTrans ((succ_add zero _).eqTrans (congrSucc (zero_add _)))

/-- For a unit `x` and `k = e c`: `x^{p^k − 1} = 1`. -/
theorem power_pred_pw (f : Γ ⊢[PRAAx] valid p e a) (hx : Γ ⊢[PRAAx] member p e x)
    {k c : PTm n} (hk : Γ ⊢[PRAAx] k ≐ e * c) :
    Γ ⊢[PRAAx] power p e a x (monus (pw p k) one) ≐ one := by
  have hpk : Γ ⊢[PRAAx] le one (pw p k) := Order.zero_lt_of_eq_succ (Common.pos_of_one_le
    (zero_lt_pw (pos f) k))
  have e1 : Γ ⊢[PRAAx] mul p e a (power p e a x (monus (pw p k) one)) x ≐ x :=
    (advance _ _ _ _ _).eqSymm.eqTrans ((power_congr (eq_succ_monus hpk)).eqSymm.eqTrans
      ((power_congr (congrAp2 powF hk (.eqRefl _))).eqTrans (frobenius_iter f hx.andE₁ c)))
  refine cancel f hx (power_lt f _ _) (identity f).andE₁ ?_
  exact (comm f _ _).eqTrans (e1.eqTrans ((left_one f hx.andE₁).eqSymm.eqTrans (comm f _ _)))

/-- `x^A = 1`, `x^B = 1` and `g + s A = t B` give `x^g = 1`. -/
theorem power_comb (f : Γ ⊢[PRAAx] valid p e a) (hx : Γ ⊢[PRAAx] lt x (pw p e))
    {g s A t B : PTm n} (hA : Γ ⊢[PRAAx] power p e a x A ≐ one)
    (hB : Γ ⊢[PRAAx] power p e a x B ≐ one) (eq : Γ ⊢[PRAAx] g + s * A ≐ t * B) :
    Γ ⊢[PRAAx] power p e a x g ≐ one := by
  have hsA : Γ ⊢[PRAAx] power p e a x (s * A) ≐ one :=
    (power_congr (mul_comm _ _)).eqTrans ((power_mul f hx _ _).eqTrans
      ((power_base_congr _ hA).eqTrans (one_power f _)))
  have htB : Γ ⊢[PRAAx] power p e a x (t * B) ≐ one :=
    (power_congr (mul_comm _ _)).eqTrans ((power_mul f hx _ _).eqTrans
      ((power_base_congr _ hB).eqTrans (one_power f _)))
  refine (right_one f (power_lt f _ _)).eqSymm.eqTrans ?_
  refine (mul_congr_right hsA.eqSymm).eqTrans ?_
  exact (power_add f hx _ _).eqSymm.eqTrans ((power_congr eq).eqTrans htB)

/-- `x^A = 1` and `x^B = 1` imply `x^(gcd A B) = 1`. -/
theorem power_gcd (f : Γ ⊢[PRAAx] valid p e a) (hx : Γ ⊢[PRAAx] lt x (pw p e))
    {A B : PTm n} (hA : Γ ⊢[PRAAx] power p e a x A ≐ one)
    (hB : Γ ⊢[PRAAx] power p e a x B ≐ one) :
    Γ ⊢[PRAAx] power p e a x (gcd A B) ≐ one :=
  .orE (bezout_at A B)
    (power_comb f.wk hx.wk hB.wk hA.wk Prf.hyp0)
    (power_comb f.wk hx.wk hA.wk hB.wk Prf.hyp0)

#print axioms power_of_rmod
#print axioms rmod_of_power
#print axioms frobenius_iter
#print axioms power_pred_pw
#print axioms power_gcd

end LeanProofs.IPRA.Algebra.FiniteFields
