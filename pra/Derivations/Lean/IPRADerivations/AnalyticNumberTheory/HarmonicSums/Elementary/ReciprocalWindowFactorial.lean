import IPRADerivations.Core.Chain
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialLcm
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowPowers

/-! # Prime-power weights from one factorial and a short correction

For `1 ≤ X ≤ Y` the total reciprocal weight at all powers of a prime
is its exponent in `(X Y)!` minus two sums of length `X`. The first
uses initial LCMs and the second retains only the smallest powers. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT_eq_left maxT_eq_right)
open FactorialLcm (excess layers excess_at excess_cut)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- All copies past `X` fall into the window or past `Y`. -/
theorem width_split (X Y j : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hxy : Γ ⊢[PRAAx] le X Y) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] monus (quo (X*Y) j) X ≐ width X Y j + monus (quo (X*Y) j) Y := by
  ipra_cases (le_total j X) as [small,large] with [hx,hxy,hj]
  · have div := Division.quo_eq_mul (Common.pos_of_one_le hx) (.eqRefl (X*Y))
    have q := Division.le_quo_of_mul_le (Common.pos_of_one_le hj) (mul_le_mul_right Y small)
    have read := congrMonus
      ((congrAp2 quoF (.eqRefl (X*Y)) (maxT_eq_left small)).eqTrans div) (.eqRefl X)
    ipra_lc [width] natEq (eq_add_of_le hxy) + natEq (eq_add_of_le q) -
      natEq (eq_add_of_le (le_trans hxy q)) - natEq read
  · have paid := Division.mul_quo_le (x := X*Y) (Common.pos_of_one_le hj)
    have q := Common.mul_cancel_le hx (le_trans (mul_le_mul_right _ large) paid)
    exact ((congrAdd (congrMonus
      (congrAp2 quoF (.eqRefl (X*Y)) (maxT_eq_right large)) (.eqRefl X)) q).eqTrans
        (add_zero _)).eqSymm

def widthsBody : PTm 2 :=
  width (fstT (var 1)) (fstT (sndT (var 1))) (pw (sndT (sndT (var 1))) (succ (var 0)))

def widths (X Y p N : PTm n) := ap2 (sumF widthsBody) N (pairT X (pairT Y p))

ipra_subst widths

theorem widths_at (X Y p i : PTm n) :
    Γ ⊢[PRAAx] inst2 widthsBody i (pairT X (pairT Y p)) ≐ width X Y (pw p (succ i)) := by
  ipra_eval! [widthsBody,subst_width,pw]

theorem excess_split (X Y p N : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hxy : Γ ⊢[PRAAx] le X Y) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] excess p (X*Y) X N ≐ widths X Y p N + excess p (X*Y) Y N := by
  refine PairedSum.sum_add_of ?_
  ipra_enter [_hi] with [hx,hxy,hp] using [subst_pairT]
  exact (excess_at _ _ _ _).eqTrans ((width_split _ _ _ hx hxy (pw_one_le hp _)).eqTrans
    (congrAdd (widths_at _ _ _ _).eqSymm (excess_at _ _ _ _).eqSymm))

/-- The two corrections together account for every omitted prime power. -/
theorem factorial_widths (X Y p N : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hxy : Γ ⊢[PRAAx] le X Y) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hn : Γ ⊢[PRAAx] le Y N) :
    Γ ⊢[PRAAx] val p (fact (X*Y)) ≐
      layers p (X*Y) X + (widths X Y p N + excess p (X*Y) Y X) := by
  have hy : Γ ⊢[PRAAx] le Y (X*Y) :=
    le_congr (one_mul Y) (.eqRefl _) (mul_le_mul_right Y hx)
  have paid : Γ ⊢[PRAAx] le (X*Y) (Y*X) :=
    le_congr (.eqRefl _) (mul_comm X Y) (le_refl _)
  have cut {T : PTm n} (h : Γ ⊢[PRAAx] le Y T) :=
    excess_cut p _ _ _ T hp.andE₁ paid h
  refine (FactorialLcm.factorial p (X*Y) X hp).eqSymm.eqTrans (congrAdd (.eqRefl _) ?_)
  exact ipra_chain [cut hy,(cut hn).eqSymm,excess_split X Y p N hx hxy
    (le_trans Common.one_le_two hp.andE₁),congrAdd (.eqRefl _)
      (excess_cut p _ _ _ _ hp.andE₁ (le_refl (X*Y)) (le_trans hxy hn))]

theorem widths_higher (X Y p N : PTm n) :
    Γ ⊢[PRAAx] widths X Y p (succ N) ≐ width X Y p + higher X Y p N := by
  refine (sum_shift widthsBody N (pairT X (pairT Y p))).eqTrans (congrAdd ?_ ?_)
  · refine (widths_at X Y p zero).eqTrans ?_
    ipra_rw [pw_one] using [subst_width]
  · refine sum_congr_bounded (shiftBody widthsBody) powerBody _ _ _ ?_
    ipra_enter [_hi] using [subst_pairT]
    rw [inst2_shiftBody]
    exact (widths_at _ _ _ _).eqTrans (power_at _ _ _ _).eqSymm

theorem factorial_higher (X Y p : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hxy : Γ ⊢[PRAAx] le X Y) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] val p (fact (X*Y)) ≐
      layers p (X*Y) X + ((width X Y p + higher X Y p Y) + excess p (X*Y) Y X) :=
  (factorial_widths X Y p (succ Y) hx hxy hp (le_succ_self Y)).eqTrans
    (congrAdd (.eqRefl _) (congrAdd (widths_higher X Y p Y) (.eqRefl _)))

#print axioms factorial_widths
#print axioms factorial_higher

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
