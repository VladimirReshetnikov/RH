import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalScaledGap
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonMassComparison

/-! # Two strict bounds on the projected moments

Both inequalities are internal statements about rational values.
A common denominator is constructed for the initial and current
triples together, including when some indices coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalCommonScale (common_positive mul_common_represents mul_common_positive
  sum_represents scaled_represents product_represents scaled_gap)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

theorem mass_gaps (j : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N) :
    let u := mass N zero
    let v := mass N one
    let x := mass N j
    let y := mass N (succ j)
    let z := mass N (succ (succ j))
    Γ ⊢[PRAAx] neg (rationalLE (add (add x (multiply (natCode two) y)) z)
      (multiply (natCode N) (multiply (add u v) x))) ⋏
      neg (rationalLE (multiply (natCode two) (add y z))
        (multiply (natCode N) (add (multiply v x) (multiply u y)))) := by
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le 5) large
  let xs := [mass N zero, mass N one, mass N two, mass N j,
    mass N (succ j), mass N (succ (succ j))]
  have he := common_positive (Γ := Γ) xs
  have hd := mul_common_positive xs hn
  have atIndex := fun k => mul_common_represents N xs (mass_nonnegative k hn)
  have hu := atIndex zero (by simp [xs])
  have hv := atIndex one (by simp [xs])
  have hw := atIndex two (by simp [xs])
  have hx := atIndex j (by simp [xs])
  have hy := atIndex (succ j) (by simp [xs])
  have hz := atIndex (succ (succ j)) (by simp [xs])
  have gaps := mass_compare j large he hu hv hw hx hy hz
  exact .andI
    (scaled_gap hn he (product_represents (sum_represents hd hu hv) hx)
      (sum_represents hd (sum_represents hd hx (scaled_represents two hy)) hz) gaps.andE₁)
    (scaled_gap hn he (sum_represents (Common.one_le_mul _ _ hd hd)
        (product_represents hv hx) (product_represents hu hy))
      (scaled_represents two (sum_represents hd hy hz)) gaps.andE₂)

#print axioms mass_gaps

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
