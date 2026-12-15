import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.PowerReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Fermat

/-!
# `rootDegree` for `k ≥ 2`, part 1: a counted label of `X^m − 1` divides `X^g − 1`

Fix a prime `p` (the packet's test), `k ≥ 1`, `m ≥ 1`, and put `P = p^k − 1`, `g = gcd(m, P)`.
Let `(e, a)` be a label counted by `factorSum(p, k, m, X^m − 1)`: `irred(p, e, a) = 1`, `a < p^e`,
`e ∣ k`, and `divides(p, e, a, m, p ∸ 1) = 1`. Then `valid p e a` holds, so the words below `p^e`
form the field `F = F_p[X]/(X^e + a)` of `GRH/Arithmetic/FiniteField`, and with `x` the class of `X`
(`Annihilator.point`):

1. `divides(p, e, a, j, p ∸ 1) = 1` ⇔ `rmod(X^j − 1) = 0` at a wide enough width
   (`rmod_cyc_of_divides`, `divides_of_rmod`; the converse uses long division and
   `GRH/Arithmetic/Residue/InverseStep.cofactor_full`), and `rmod(X^j − 1) = 0` ⇔ `x^j = 1`
   (`power_of_rmod`, `rmod_of_power`, from `Annihilator.point_power`).
2. `x^m = 1` makes `x` a unit (`member_of_root`). Iterating Frobenius (`Fermat.fixed`) along
   `k = e c` gives `x^{p^k} = x`, so `x^P = 1` by cancellation (`power_pred_pw`).
3. Bézout's identity for `g = gcd(m, P)` gives `x^g = 1` (`power_comb`), hence
   `divides(p, e, a, g, p ∸ 1) = 1` (`divides_gcd`). In particular `e ≤ g`.

The termwise comparison of the packet sums is the next module, `RootDegreeUpper`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.RootDegree

open_ipra exports
open Annihilator
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H e a M j x : PTm n}

/-- The monic word of `X^j − 1`. -/
abbrev cyc (p j : PTm n) : PTm n := fullWord p j (monus p one)

private theorem sub_width {d v N : PTm n} (h : Γ ⊢[PRAAx] le (d + v) N) :
    Γ ⊢[PRAAx] le v (monus N d) :=
  le_congr (.eqRefl _) (Common.monus_of_eq ((eq_add_of_le h).eqTrans (add_assoc _ _ _))).eqSymm
    (le_add_right _ _)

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

/-! ## Step 1: packet divisibility and powers of the class of `X` -/

/-- A packet divisor of `X^j − 1` reduces it to `0`, at any width `width M` with `j ≤ M`. -/
theorem rmod_cyc_of_divides (hp2 : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a (pw p e))
    (hj : Γ ⊢[PRAAx] le one j) (hjM : Γ ⊢[PRAAx] le j M)
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a j (monus p one)) ≐ succ zero) :
    Γ ⊢[PRAAx] rmod p (width M) e a (cyc p j) ≐ zero := by
  have hp := le_trans Common.one_le_two hp2
  have hjN : Γ ⊢[PRAAx] lt j (width M) := lt_of_le_of_lt hjM (room M)
  have dec := word_of_divides_at_width hp2 ha (pred_lt_pw hp2 hj) hjN hdiv
  have ej := dec.andE₁
  have heN : Γ ⊢[PRAAx] le e (width M) := le_trans ej (le_of_lt hjN)
  have e1 : Γ ⊢[PRAAx] succ j ≐ e + succ (monus j e) :=
    ((add_succ _ _).eqTrans (congrSucc (eq_add_of_le ej).eqSymm)).eqSymm
  have hY := lt_of_lt_of_le (full_lt hp2 dec.andE₂.andE₁)
    (pw_le_pw_exp hp (sub_width (le_congr e1 (.eqRefl _) hjN)))
  refine (rmod_congr_arg dec.andE₂.andE₂.eqSymm).eqTrans ?_
  refine (rmod_congr_arg (pmul_comm _ _ _ _ hp)).eqTrans ?_
  exact red_mul_zero hp2 ha heN hY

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

/-- `rmod(X^j − 1) = 0` gives the packet's `divides(p, e, a, j, p ∸ 1) = 1`. -/
theorem divides_of_rmod (hp2 : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a (pw p e))
    (hj : Γ ⊢[PRAAx] le one j) (eM : Γ ⊢[PRAAx] le e M) (hjM : Γ ⊢[PRAAx] le j M)
    (z : Γ ⊢[PRAAx] rmod p (width M) e a (cyc p j) ≐ zero) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a j (monus p one)) ≐ succ zero := by
  have hp := le_trans Common.one_le_two hp2
  have eN := le_trans eM (fits M)
  have hjN : Γ ⊢[PRAAx] lt j (width M) := lt_of_le_of_lt hjM (room M)
  have hw := pred_lt_pw hp2 hj
  have hA : Γ ⊢[PRAAx] lt (cyc p j) (pw p (width M)) := full_lt_width hp2 hw hjN
  -- The degree: a nonzero word below `p^e` is its own remainder.
  have ej : Γ ⊢[PRAAx] le e j := by
    refine .orE (lt_or_le j e) ?_ Prf.hyp0
    have small : (lt j e :: Γ) ⊢[PRAAx] lt (cyc p j) (pw p e) :=
      lt_of_lt_of_le (full_lt hp2.wk hw.wk) (pw_le_pw_exp hp.wk Prf.hyp0)
    exact .botE _ ((monic_ne hp.wk j (monus p one)).impE
      ((rmod_low hp2.wk ha.wk eN.wk small).eqSymm.eqTrans z.wk))
  -- `Q · F = X^j − 1` for the quotient `Q`.
  have sp := msplit hp2 ha eN _ hA
  have hQF : Γ ⊢[PRAAx] pmul p (width M) (qmod p (width M) e a (cyc p j)) (fullWord p e a) ≐ cyc p j :=
    ((padd_comm _ _ hp _ _).eqTrans (padd_zero_right _ _ hp (pmul_lt _ _ _ _ hp))).eqSymm.eqTrans
      ((four_congr addProg (.eqRefl _) (.eqRefl _) z.eqSymm (.eqRefl _)).eqTrans sp)
  have hv : Γ ⊢[PRAAx] le (e + succ j) (width M) := by ipra_le! with [eM, hjM] using [width]
  have hQ := qmod_small hp2 ha eN hv
    (lt_of_lt_of_le (full_lt hp2 hw) (pw_le_pw_exp hp (le_add_left (succ j) e)))
  have hwN : Γ ⊢[PRAAx] le (succ j + e) (width M) := le_congr (add_comm _ _) (.eqRefl _) hv
  have hcof := cofactor_full hp2 ha hw ej hjN hQ hwN
    (Order.succ_le_succ (Common.monus_le_self j e)) hQF
  refine divides_of_word (b := rem (qmod p (width M) e a (cyc p j)) (pw p (monus j e)))
    hp2 ha (rem_pw_lt hp) hw ej hjN ?_
  exact (pmul_comm _ _ _ _ hp).eqTrans
    ((four_congr mulProg (.eqRefl _) (.eqRefl _) hcof.eqSymm (.eqRefl _)).eqTrans hQF)

/-! ## Step 2: the class of `X` is a unit of order dividing `p^k − 1` -/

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

/-! ## Step 3: the label divides `X^g − 1` -/

/-- A label `(e, a)` with `valid p e a`, `k = e c`, dividing `X^m − 1` (`m ≥ 1`), divides
`X^g − 1` for `g = gcd(m, p^k − 1)`. -/
theorem divides_gcd {k c m : PTm n} (f : Γ ⊢[PRAAx] valid p e a) (hk : Γ ⊢[PRAAx] k ≐ e * c)
    (hm : Γ ⊢[PRAAx] le one m)
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a m (monus p one)) ≐ succ zero) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides
      (five p e a (gcd m (monus (pw p k) one)) (monus p one)) ≐ succ zero := by
  have hp2 := base f
  have ha := f.andE₂.andE₂.andE₁
  have xlt := point_lt f
  have r1 := power_of_rmod f hm (le_add_right e m) (le_add_left m e)
    (rmod_cyc_of_divides hp2 ha hm (le_add_left m e) hdiv)
  have hxm := member_of_root f xlt hm r1
  have r2 := power_pred_pw f hxm hk
  have r3 : Γ ⊢[PRAAx] power p e a (point p e a) (gcd m (monus (pw p k) one)) ≐ one :=
    .orE (bezout_at m (monus (pw p k) one))
      (power_comb f.wk xlt.wk r2.wk r1.wk Prf.hyp0)
      (power_comb f.wk xlt.wk r1.wk r2.wk Prf.hyp0)
  have hg : Γ ⊢[PRAAx] le one (gcd m (monus (pw p k) one)) :=
    Common.one_le_of_pos (Foundations.ChineseRemainder.gcd_pos (Common.pos_of_one_le hm))
  let g := gcd m (monus (pw p k) one)
  exact divides_of_rmod hp2 ha hg (le_add_right e g) (le_add_left g e)
    (rmod_of_power f hg (le_add_right e g) (le_add_left g e) r3)

#print axioms divides_of_rmod
#print axioms divides_gcd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.RootDegree
