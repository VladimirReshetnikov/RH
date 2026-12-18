import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicDyadic

/-! # Comparing harmonic logarithms of products of powers

All factors are read on one mesh. A comparison with the product keeps
the lower bound exact and uses at most one unit per power and per join
on the upper side. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicPowerPair

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open HarmonicDyadic (harmonicLogNumerator harmonic_log_numerator_mul_bounds
  harmonic_log_numerator_pow_bounds harmonic_log_numerator_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M L x y a b : PTm n}

theorem left_paid (x y : PTm n) (hy : Γ ⊢[PRAAx] le one y)
    (paid : Γ ⊢[PRAAx] le (M*(x*y)) L) : Γ ⊢[PRAAx] le (M*x) L :=
  le_trans (mul_le_mul_left M (le_congr (Common.mul_one_right x) (.eqRefl _) (mul_le_mul_left x hy))) paid

theorem right_paid (x y : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (paid : Γ ⊢[PRAAx] le (M*(x*y)) L) : Γ ⊢[PRAAx] le (M*y) L :=
  le_trans (mul_le_mul_left M (le_congr (one_mul y) (.eqRefl _) (mul_le_mul_right y hx))) paid

theorem bounds (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y)
    (paid : Γ ⊢[PRAAx] le (M*(pw x a*pw y b)) L) :
    let H (j : PTm n) := harmonicLogNumerator M j (fact L)
    let S := a*H x+b*H y
    let P := H (pw x a*pw y b)
    Γ ⊢[PRAAx] le S P ⋏ le P (S+(a+b+one)*quo (fact L) M) := by
  intro H S P
  have left := harmonic_log_numerator_pow_bounds hM hx (left_paid _ _ (pw_one_le hy b) paid)
  have right := harmonic_log_numerator_pow_bounds hM hy (right_paid _ _ (pw_one_le hx a) paid)
  have both := harmonic_log_numerator_mul_bounds hM (pw_one_le hx a) (pw_one_le hy b) paid
  exact .andI (le_trans (add_le_add₂ left.andE₁ right.andE₁) both.andE₁)
    (by ipra_le! with [left.andE₂,right.andE₂,both.andE₂] using [P,S,H])

theorem upper_triple {z c : PTm n} (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x)
    (hy : Γ ⊢[PRAAx] le one y) (hz : Γ ⊢[PRAAx] le one z)
    (paid : Γ ⊢[PRAAx] le (M*((pw x a*pw y b)*pw z c)) L) :
    let H (t : PTm n) := harmonicLogNumerator M t (fact L)
    Γ ⊢[PRAAx] le (H ((pw x a*pw y b)*pw z c))
      (a*H x+b*H y+c*H z+(a+b+c+two)*quo (fact L) M) := by
  intro H
  have hA := Common.one_le_mul _ _ (pw_one_le hx a) (pw_one_le hy b)
  have near := (bounds hM hx hy (left_paid _ _ (pw_one_le hz c) paid)).andE₂
  have far := (harmonic_log_numerator_pow_bounds hM hz (right_paid _ _ hA paid)).andE₂
  have both := (harmonic_log_numerator_mul_bounds hM hA (pw_one_le hz c) paid).andE₂
  ipra_le! with [near,far,both] using [H]

theorem compare {v w c d i j r s : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] le one i) (hj : Γ ⊢[PRAAx] le one j)
    (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y)
    (hv : Γ ⊢[PRAAx] le one v) (hw : Γ ⊢[PRAAx] le one w)
    (range : Γ ⊢[PRAAx] le (pw i r*pw j s) ((pw x a*pw y b)*(pw v c*pw w d)))
    (paid : Γ ⊢[PRAAx] le (M*((pw x a*pw y b)*(pw v c*pw w d))) L) :
    let H (t : PTm n) := harmonicLogNumerator M t (fact L)
    Γ ⊢[PRAAx] le (r*H i+s*H j)
      (a*H x+b*H y+c*H v+d*H w+(a+b+c+d+num 3)*quo (fact L) M) := by
  intro H
  have left := (bounds hM hi hj (le_trans (mul_le_mul_left M range) paid)).andE₁
  have hA := Common.one_le_mul _ _ (pw_one_le hx a) (pw_one_le hy b)
  have hB := Common.one_le_mul _ _ (pw_one_le hv c) (pw_one_le hw d)
  have right := le_trans (le_trans left (harmonic_log_numerator_mono range))
    (harmonic_log_numerator_mul_bounds hM hA hB paid).andE₂
  have A := (bounds hM hx hy (left_paid _ _ hB paid)).andE₂
  have B := (bounds hM hv hw (right_paid _ _ hA paid)).andE₂
  ipra_le! with [right,A,B] using [H]

#print axioms bounds
#print axioms upper_triple
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicPowerPair
