import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogNode
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure

/-!
# The log and kernel clock guards from one linear lower bound on each clock

Notation as in `WindowLogNode`: at the base datum `x` the base grid `g₀` has the shift `u/v'`
(`u = u₀`, `v' = v₀`), the kernel clock `q` and the log clock `P = p ∸ v`. The guards
`logClockGuard g₀ U S x` and `kernelGuard g₀ U K S x` are, with `V = U + 1`, `a = K V`,
`B = 1 + 3^V V`, `B' = 1 + 3^a a`:

  `3^V · 7u · 2^(S+4) ≤ 2^P v'`;
  `3^V · 7u · 2^(S+4) ≤ 2^q v'`, `S + 4 ≤ q`, `8(B'+1) ≤ 2^q`, `2(B+1) · 2^(S+2) · 2B' ≤ 2^q`.

All left sides are nondecreasing in `U` and `S`. Proved here, as object derivations for free terms:

* `three_pow_le`, `le_unit_self`, `three_pow_mul_le`, `seven_le`: `3^a ≤ 2^(2a)`, `a ≤ 2^a`,
  `3^a a ≤ 2^(3a)`, `7u ≤ 2^(u+3)`;
* `log_clock_guard`: for `U ≤ Ū`, `S ≤ S̄`, `1 ≤ v'` and

    `2(Ū+1) + u + S̄ + 7 ≤ P`,

  the log clock guard `logClockGuard g₀ U S x`;
* `kernel_clock_guard`: for `U ≤ Ū`, `S ≤ S̄`, `1 ≤ v'` and

    `3(K+1)(Ū+1) + u + S̄ + 7 ≤ q`,

  the kernel guard `kernelGuard g₀ U K S x`. (The four parts need `q ≥ 2V + u + S + 7`,
  `q ≥ S + 4`, `q ≥ 3a + 5` and `q ≥ 3V + 3a + S + 7`.)

So each clock guard is one linear lower bound on the clock, in the bounds `Ū`, `S̄` of the radius and
the precision. Not proved here: the hypotheses of `log_clock_guard`, `kernel_clock_guard` (they are
discharged on the schedule in `WindowGuardsPole`, except the linear lower bounds on the clocks).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowGuardsClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open WindowLogNode (logClockGuard kernelGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Powers of two -/

theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] unit a ≐ unit b :=
  congrAp2 powF h (.eqRefl _)

theorem unit_add (a b : PTm n) : Γ ⊢[PRAAx] unit (a+b) ≐ unit a*unit b := pw_add two a b

theorem unit_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (unit a) (unit b) :=
  pw_le_pw_exp Common.one_le_two h

theorem unit_le_mul (a : PTm n) {v : PTm n} (hv : Γ ⊢[PRAAx] le one v) : Γ ⊢[PRAAx] le (unit a) (unit a*v) :=
  le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (unit a) hv)

theorem unit_five : Γ ⊢[PRAAx] unit (num 5 : PTm n) ≐ num 32 := pw_numeral 2 5

/-- `3^a ≤ 2^(2a)`. -/
theorem three_pow_le (a : PTm n) : Γ ⊢[PRAAx] le (pw (num 3) a) (unit (two*a)) := by
  have h34 : Γ ⊢[PRAAx] le (num 3) (pw two two) :=
    le_congr (.eqRefl _) (Common.pw_two two).eqSymm (by ipra_le 1)
  exact le_congr (.eqRefl _) (pw_pow two two a) (pw_le_pw a h34)

/-- `a ≤ 2^a`. -/
theorem le_unit_self (a : PTm n) : Γ ⊢[PRAAx] le a (unit a) :=
  le_trans (le_succ_self a) (RationalClosure.succ_le_two_pow a)

/-- `3^a · a ≤ 2^(3a)`. -/
theorem three_pow_mul_le (a : PTm n) : Γ ⊢[PRAAx] le (pw (num 3) a*a) (unit (num 3*a)) :=
  le_congr (.eqRefl _) ((unit_add (two*a) a).eqSymm.eqTrans (unit_congr (by ipra_ring)))
    (Common.mul_le_mul (three_pow_le a) (le_unit_self a))

/-- `7u ≤ 2^(u+3)`. -/
theorem seven_le (u : PTm n) : Γ ⊢[PRAAx] le (num 7*u) (unit (u+num 3)) := by
  have e : Γ ⊢[PRAAx] unit (u+num 3) ≐ unit u*num 8 :=
    (unit_add u (num 3)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 3))
  have h := le_unit_self (Γ := Γ) u
  have r : Γ ⊢[PRAAx] le (num 7*u) (unit u*num 8) := by ipra_le 8*sl h+𝔞 u
  exact le_congr (.eqRefl _) e.eqSymm r

/-- `3^V · 7u · 2^(S+4) ≤ 2^(2V + (u+3) + (S+4))`. -/
theorem base_le (V u S : PTm n) :
    Γ ⊢[PRAAx] le (pw (num 3) V*(num 7*u)*unit (succ (succ (succ (succ S)))))
      (unit (two*V+(u+num 3)+succ (succ (succ (succ S))))) :=
  le_congr (.eqRefl _) ((unit_add _ _).eqTrans (congrMul (unit_add _ _) (.eqRefl _))).eqSymm
    (Common.mul_le_mul (Common.mul_le_mul (three_pow_le V) (seven_le u)) (le_refl _))

/-! ### The log clock guard -/

/-- The log clock guard from `U ≤ Ub`, `S ≤ Sb`, `1 ≤ v'` and `2(Ub+1) + u + Sb + 7 ≤ p ∸ v`. -/
theorem log_clock_guard (g₀ : Grid) (U S x Ub Sb : PTm n)
    (hU : Γ ⊢[PRAAx] le U Ub) (hS : Γ ⊢[PRAAx] le S Sb)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x))
    (hL : Γ ⊢[PRAAx] le (two*(Ub+one)+scalarAt g₀.shiftNumerator x+Sb+num 7)
      (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x))) :
    Γ ⊢[PRAAx] logClockGuard g₀ U S x := by
  unfold logClockGuard
  have hexp : Γ ⊢[PRAAx] le (two*(U+one)+(scalarAt g₀.shiftNumerator x+num 3)+succ (succ (succ (succ S))))
      (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x)) := by
    ipra_le sl hL+2*sl hU+sl hS
  exact le_trans (base_le (U+one) _ S) (le_trans (unit_mono hexp) (unit_le_mul _ hv))

/-! ### The kernel clock guard -/

/-- The kernel guard from `U ≤ Ub`, `S ≤ Sb`, `1 ≤ v'` and `3(K+1)(Ub+1) + u + Sb + 7 ≤ q`. -/
theorem kernel_clock_guard (g₀ : Grid) (U K S x Ub Sb : PTm n)
    (hU : Γ ⊢[PRAAx] le U Ub) (hS : Γ ⊢[PRAAx] le S Sb)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x))
    (hq : Γ ⊢[PRAAx] le (num 3*(K+one)*(Ub+one)+scalarAt g₀.shiftNumerator x+Sb+num 7)
      (scalarAt g₀.kernelClock x)) :
    Γ ⊢[PRAAx] kernelGuard g₀ U K S x := by
  unfold kernelGuard
  -- `3^V · 7u · 2^(S+4) ≤ 2^q v'`
  have e1 : Γ ⊢[PRAAx] le (two*(U+one)+(scalarAt g₀.shiftNumerator x+num 3)+succ (succ (succ (succ S))))
      (scalarAt g₀.kernelClock x) := by
    ipra_le sl hq+3*𝔞 K*(𝔞 Ub+1)+𝔞 Ub+1+2*sl hU+sl hS
  have g1 := le_trans (base_le (Γ := Γ) (U+one) (scalarAt g₀.shiftNumerator x) S)
    (le_trans (unit_mono e1) (unit_le_mul _ hv))
  -- `S + 4 ≤ q`
  have g2 : Γ ⊢[PRAAx] le (succ (succ (succ (succ S)))) (scalarAt g₀.kernelClock x) := by
    ipra_le sl hq+3*(𝔞 K+1)*(𝔞 Ub+1)+𝔞 (scalarAt g₀.shiftNumerator x)+sl hS+3
  -- `8(B'+1) ≤ 2^q`
  have hB := three_pow_mul_le (Γ := Γ) (K*(U+one))
  have hX := unit_positive (Γ := Γ) (num 3*(K*(U+one)))
  have e3 : Γ ⊢[PRAAx] le (num 3*(K*(U+one))+num 5) (scalarAt g₀.kernelClock x) := by
    ipra_le sl hq+3*𝔞 K*sl hU+3*(𝔞 Ub+1)+𝔞 (scalarAt g₀.shiftNumerator x)+𝔞 Sb+2
  have hW3 : Γ ⊢[PRAAx] le (unit (num 3*(K*(U+one)))*num 32) (unit (scalarAt g₀.kernelClock x)) :=
    le_congr ((unit_add _ _).eqTrans (congrMul (.eqRefl _) unit_five)) (.eqRefl _) (unit_mono e3)
  have g3 : Γ ⊢[PRAAx] le (num 8*(one+pw (num 3) (K*(U+one))*(K*(U+one))+one)) (unit (scalarAt g₀.kernelClock x)) := by
    ipra_le sl hW3+8*sl hB+24*sl hX+8
  -- `2(B+1) · 2^(S+2) · 2B' ≤ 2^q`
  have hA := three_pow_mul_le (Γ := Γ) (U+one)
  have hZ := unit_positive (Γ := Γ) (num 3*(U+one))
  have e4 : Γ ⊢[PRAAx] le (num 3*(U+one)+num 3*(K*(U+one))+succ (succ S)+num 5) (scalarAt g₀.kernelClock x) := by
    ipra_le sl hq+3*(𝔞 K+1)*sl hU+𝔞 (scalarAt g₀.shiftNumerator x)+sl hS
  have hW4 : Γ ⊢[PRAAx] le (unit (num 3*(U+one))*unit (num 3*(K*(U+one)))*unit (succ (succ S))*num 32)
      (unit (scalarAt g₀.kernelClock x)) :=
    le_congr ((unit_add _ _).eqTrans (congrMul ((unit_add _ _).eqTrans (congrMul (unit_add _ _) (.eqRefl _))) unit_five))
      (.eqRefl _) (unit_mono e4)
  have g4 : Γ ⊢[PRAAx] le (two*(one+pw (num 3) (U+one)*(U+one)+one)*
      (unit (succ (succ S))*(two*(one+pw (num 3) (K*(U+one))*(K*(U+one)))))) (unit (scalarAt g₀.kernelClock x)) := by
    ipra_le sl hW4+𝔞 (unit (succ (succ S)))*(8+24*sl hZ+20*sl hX+28*sl hZ*sl hX+
      4*(2+𝔞 (unit (num 3*(U+one))))*sl hB+4*sl hA*(1+𝔞 (pw (num 3) (K*(U+one))*(K*(U+one)))))
  exact .andI g1 (.andI g2 (.andI g3 g4))

#print axioms log_clock_guard
#print axioms kernel_clock_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowGuardsClock
