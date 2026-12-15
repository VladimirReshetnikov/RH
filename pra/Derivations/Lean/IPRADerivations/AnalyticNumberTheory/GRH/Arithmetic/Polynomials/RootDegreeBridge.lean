import IPRADerivations.Algebra.FiniteFields.CyclotomicRoots

/-!
# `rootDegree` for `k ≥ 2`, part 1: a counted label of `X^m − 1` divides `X^g − 1`

Bridges the GRH packet's divisibility bit `PacketPolynomial.divides` to the general cyclotomic
root library in `Algebra.FiniteFields.CyclotomicRoots`:

* `rmod_cyc_of_divides`, `divides_of_rmod`: `divides(p, e, a, j, p ∸ 1) = 1` ⇔ `rmod(X^j − 1) = 0`
  at a wide enough width (the converse uses `GRH/Arithmetic/Residue/InverseStep.cofactor_full`).
* `divides_gcd`: a counted `valid` label dividing `X^m − 1` with `k = e c` satisfies
  `divides(p, e, a, gcd(m, p^k − 1), p ∸ 1) = 1` (using `power_of_rmod`, `power_pred_pw`,
  and `power_gcd` from `Algebra.FiniteFields.CyclotomicRoots`).

The termwise comparison of the packet sums is the next module, `RootDegreeUpper`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.RootDegree

open_ipra exports
open Annihilator
open LeanProofs.IPRA.Algebra.FiniteFields
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p e a M j : PTm n}

private theorem sub_width {d v N : PTm n} (h : Γ ⊢[PRAAx] le (d + v) N) :
    Γ ⊢[PRAAx] le v (monus N d) :=
  le_congr (.eqRefl _) (Common.monus_of_eq ((eq_add_of_le h).eqTrans (add_assoc _ _ _))).eqSymm
    (le_add_right _ _)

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
  have r3 := power_gcd f xlt r1 r2
  have hg : Γ ⊢[PRAAx] le one (gcd m (monus (pw p k) one)) :=
    Common.one_le_of_pos (Foundations.ChineseRemainder.gcd_pos (Common.pos_of_one_le hm))
  let g := gcd m (monus (pw p k) one)
  exact divides_of_rmod hp2 ha hg (le_add_right e g) (le_add_left g e)
    (rmod_of_power f hg (le_add_right e g) (le_add_left g e) r3)

#print axioms divides_of_rmod
#print axioms divides_gcd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.RootDegree
