import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleFactorial
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure
import IPRADerivations.Foundations.PowerTactics

/-!
# Factorial against geometric growth, and the arithmetic of the stage guards

Natural-number facts used to derive the degree guards of the anchored pole-sum continuation from
its schedule (`ScheduleGuardsAnchor`, `ScheduleGuardsSides`). All statements are object derivations
for free terms.

* `geometric_le_factorial`: **`C·a^m ≤ m!` if `C ≤ 2^m` and `16·a ≤ m`**
  (`SlackScheduleFactorial.dyadic_power_le_factorial`: `2^m·a^m ≤ m!` for `16·a ≤ m`);
* `factorialFloor C a = ⌈log₂ C⌉ + 16·a` (`binaryLength C + 16·a`) and
  `geometric_le_factorial_floor`: `C·a^m ≤ m!` for every `m ≥ factorialFloor C a` (the explicit
  threshold `m₀(C,a)`; the hypothesis is monotone in `m`, so the bound propagates upward);
* `geometric_factorial_step`: the one-step propagation `C·a^m ≤ m!`, `a ≤ m+1` ⟹
  `C·a^(m+1) ≤ (m+1)!`;
* `linear_le_dyadic`: `m·C ≤ 2^m` if `2·C ≤ 2^c` and `2·c ≤ m`;
* `dyadic_fifth`: `2^(5m) = 32^m`; `dyadic_low`: `2^E ≤ 32^m·2^c` if `E ≤ 5m + c`;
  `dyadic_high`: `2^E ≤ 2^M·2^c` if `E ≤ M + c`;
* `scaled_chain`: the ordered-semiring step behind the two factorial guards: from `Xu·c ≤ XR·XV`,
  `Xa·Xg ≤ c·Xv`, `Y ≤ Xg·Y0`, `2·Y0·XR ≤ F` and `1 ≤ c`, `2·(Xu·Xa)·Y ≤ (XV·Xv)·F`;
* `anchor_factorial_guard`: **the factorial guard of the mixed-degree change of centre**: if
  `U·64 ≤ R·V`, `a·g ≤ 64·v`, `E ≤ g^m·E0` and `2·Λ·E0·R^m ≤ m!`, then
  `2·(U·a)^m·Λ·E ≤ (V·v)^m·m!`;
* `ratio_guard_low`, `ratio_guard_high`: `2·U ≤ 8V·(m+1)` and `2·10U ≤ 16V·(m+1)` if
  `U·64 ≤ R·V` and `16·R ≤ m`.

Not proved here: nothing is assumed beyond the displayed order hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsFactorial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open SlackScheduleFactorial (dyadic_power_le_factorial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Cancellation and powers of two -/

/-- Cancellation of a positive factor. -/
theorem le_cancel {d a b : PTm n} (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] le (d*a) (d*b)) :
    Γ ⊢[PRAAx] le a b :=
  mul_le_cancel_at (Common.pos_of_one_le hd) h

theorem one_le_two : Γ ⊢[PRAAx] le (one : PTm n) two := le_succ_self one

/-- `X ≤ e·X` for `1 ≤ e`. -/
theorem le_mul_of_one_le (e X : PTm n) (he : Γ ⊢[PRAAx] le one e) : Γ ⊢[PRAAx] le X (e*X) :=
  le_congr (one_mul X) (.eqRefl _) (mul_le_mul_right X he)

/-- `2^(5m) = 32^m`. -/
theorem dyadic_fifth (m : PTm n) : Γ ⊢[PRAAx] pw two (num 5*m) ≐ pw (num 32) m :=
  (pw_pow two (num 5) m).eqSymm.eqTrans
    (congrAp2 powF (.eqRefl m) (show Γ ⊢[PRAAx] pw two (num 5) ≐ num 32 from pw_numeral 2 5))

/-- `2^E ≤ 32^m·2^c` if `E ≤ 5m + c`. -/
theorem dyadic_low (E m c : PTm n) (h : Γ ⊢[PRAAx] le E (num 5*m+c)) :
    Γ ⊢[PRAAx] le (pw two E) (pw (num 32) m*pw two c) :=
  le_congr (.eqRefl _) ((pw_add two (num 5*m) c).eqTrans (congrMul (dyadic_fifth m) (.eqRefl _)))
    (pw_le_pw_exp one_le_two h)

/-- `2^E ≤ 2^M·2^c` if `E ≤ M + c`. -/
theorem dyadic_high (E M c : PTm n) (h : Γ ⊢[PRAAx] le E (M+c)) :
    Γ ⊢[PRAAx] le (pw two E) (pw two M*pw two c) :=
  le_congr (.eqRefl _) (pw_add two M c) (pw_le_pw_exp one_le_two h)

/-! ### Factorial against geometric growth -/

/-- **`C·a^m ≤ m!` if `C ≤ 2^m` and `16·a ≤ m`.** -/
theorem geometric_le_factorial (C a m : PTm n) (hC : Γ ⊢[PRAAx] le C (pw two m))
    (ha : Γ ⊢[PRAAx] le (num 16*a) m) : Γ ⊢[PRAAx] le (C*pw a m) (fact m) :=
  le_trans (mul_le_mul_right (pw a m) hC) (dyadic_power_le_factorial a m ha)

/-- The threshold `m₀(C,a) = ⌈log₂ C⌉ + 16·a`. -/
def factorialFloor (C a : PTm n) : PTm n := binaryLength C+num 16*a
ipra_subst factorialFloor [subst_binaryLength]

/-- **`C·a^m ≤ m!` for every `m ≥ ⌈log₂ C⌉ + 16·a`.** -/
theorem geometric_le_factorial_floor (C a m : PTm n)
    (hm : Γ ⊢[PRAAx] le (factorialFloor C a) m) : Γ ⊢[PRAAx] le (C*pw a m) (fact m) := by
  unfold factorialFloor at hm
  have h1 : Γ ⊢[PRAAx] le (binaryLength C) m := le_trans (le_add_right _ _) hm
  have h2 : Γ ⊢[PRAAx] le (num 16*a) m := le_trans (le_add_left _ _) hm
  exact geometric_le_factorial C a m
    (le_trans (binary_length_correct C).andE₁ (pw_le_pw_exp one_le_two h1)) h2

/-- The one-step propagation: `C·a^m ≤ m!` and `a ≤ m+1` give `C·a^(m+1) ≤ (m+1)!`. -/
theorem geometric_factorial_step (C a m : PTm n) (ha : Γ ⊢[PRAAx] le a (succ m))
    (ih : Γ ⊢[PRAAx] le (C*pw a m) (fact m)) : Γ ⊢[PRAAx] le (C*pw a (succ m)) (fact (succ m)) :=
  le_congr ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl C) (pw_succ a m).eqSymm))
    (fact_succ m zero).eqSymm (Common.mul_le_mul ih ha)

/-- `m·C ≤ 2^m` if `2·C ≤ 2^c` and `2·c ≤ m`. -/
theorem linear_le_dyadic (C c m : PTm n) (hC : Γ ⊢[PRAAx] le (two*C) (pw two c))
    (hm : Γ ⊢[PRAAx] le (two*c) m) : Γ ⊢[PRAAx] le (m*C) (pw two m) := by
  have hcm : Γ ⊢[PRAAx] le c m := by ipra_le! with [hm]
  have e := eq_add_of_le hcm
  have h1 : Γ ⊢[PRAAx] le m (two*succ (monus m c)) := by ipra_le! with [hm, e]
  have h2 := RationalClosure.succ_le_two_pow (Γ := Γ) (monus m c)
  have h3 : Γ ⊢[PRAAx] le m (two*pw two (monus m c)) := le_trans h1 (mul_le_mul_left two h2)
  have h4 : Γ ⊢[PRAAx] le (m*(two*C)) ((two*pw two (monus m c))*pw two c) := Common.mul_le_mul h3 hC
  have hp : Γ ⊢[PRAAx] pw two m ≐ pw two c*pw two (monus m c) :=
    (congrAp2 powF e (.eqRefl two)).eqTrans (pw_add two c (monus m c))
  have h5 : Γ ⊢[PRAAx] le (two*(m*C)) (two*pw two m) :=
    le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] (two*pw two (monus m c))*pw two c ≐
      two*(pw two c*pw two (monus m c))).eqTrans (congrMul (.eqRefl two) hp.eqSymm)) h4
  exact le_cancel one_le_two h5

/-! ### The ordered-semiring step of the factorial guards -/

/-- From `Xu·c ≤ XR·XV`, `Xa·Xg ≤ c·Xv`, `Y ≤ Xg·Y0`, `2·Y0·XR ≤ F`, `1 ≤ c`:
`2·(Xu·Xa)·Y ≤ (XV·Xv)·F`. -/
theorem scaled_chain (c Xu Xa Xg XR XV Xv F Y Y0 : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (s1 : Γ ⊢[PRAAx] le (Xu*c) (XR*XV)) (sag : Γ ⊢[PRAAx] le (Xa*Xg) (c*Xv))
    (hE : Γ ⊢[PRAAx] le Y (Xg*Y0)) (fac : Γ ⊢[PRAAx] le ((two*Y0)*XR) F) :
    Γ ⊢[PRAAx] le (two*(Xu*Xa)*Y) ((XV*Xv)*F) := by
  have i0 : Γ ⊢[PRAAx] le (c*(two*(Xu*Xa)*Y)) (c*(two*(Xu*Xa)*(Xg*Y0))) :=
    mul_le_mul_left c (mul_le_mul_left _ hE)
  have i1 : Γ ⊢[PRAAx] le ((Xu*c)*((Xa*Xg)*(two*Y0))) ((XR*XV)*((c*Xv)*(two*Y0))) :=
    Common.mul_le_mul s1 (mul_le_mul_right _ sag)
  have i2 : Γ ⊢[PRAAx] le ((c*(XV*Xv))*((two*Y0)*XR)) ((c*(XV*Xv))*F) := mul_le_mul_left _ fac
  have i1' : Γ ⊢[PRAAx] le (c*(two*(Xu*Xa)*(Xg*Y0))) ((c*(XV*Xv))*((two*Y0)*XR)) :=
    le_congr (by ipra_ring) (by ipra_ring) i1
  have i2' : Γ ⊢[PRAAx] le ((c*(XV*Xv))*((two*Y0)*XR)) (c*((XV*Xv)*F)) :=
    le_congr (.eqRefl _) (by ipra_ring) i2
  exact le_cancel hc (le_trans i0 (le_trans i1' i2'))

/-- **The factorial guard of the mixed-degree change of centre.** If `U·64 ≤ R·V`, `a·g ≤ 64·v`,
`E ≤ g^m·E0` and `2·Λ·E0·R^m ≤ m!`, then `2·(U·a)^m·Λ·E ≤ (V·v)^m·m!`. -/
theorem anchor_factorial_guard (U V R Λ a v g E E0 m : PTm n)
    (reach : Γ ⊢[PRAAx] le (U*num 64) (R*(V*one)))
    (hag : Γ ⊢[PRAAx] le (a*g) (num 64*v))
    (hE : Γ ⊢[PRAAx] le E (pw g m*E0))
    (fac : Γ ⊢[PRAAx] le ((two*(Λ*E0))*pw R m) (fact m)) :
    Γ ⊢[PRAAx] le (two*pw (U*a) m*(Λ*E)) (pw (V*v) m*fact m) := by
  have hc : Γ ⊢[PRAAx] le one (pw (num 64) m) := pw_one_le (by ipra_le!) m
  have s1 : Γ ⊢[PRAAx] le (pw U m*pw (num 64) m) (pw R m*pw V m) :=
    le_congr (pw_mul_bases U (num 64) m)
      ((congrAp2 powF (.eqRefl m) (congrMul (.eqRefl R) (Common.mul_one_right V))).eqTrans
        (pw_mul_bases R V m)) (pw_le_pw m reach)
  have sag : Γ ⊢[PRAAx] le (pw a m*pw g m) (pw (num 64) m*pw v m) :=
    le_congr (pw_mul_bases a g m) (pw_mul_bases (num 64) v m) (pw_le_pw m hag)
  have hE' : Γ ⊢[PRAAx] le (Λ*E) (pw g m*(Λ*E0)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left Λ hE)
  have core := scaled_chain (pw (num 64) m) (pw U m) (pw a m) (pw g m) (pw R m) (pw V m) (pw v m)
    (fact m) (Λ*E) (Λ*E0) hc s1 sag hE' fac
  exact le_congr (congrMul (congrMul (.eqRefl two) (pw_mul_bases U a m).eqSymm) (.eqRefl _))
    (congrMul (pw_mul_bases V v m).eqSymm (.eqRefl _)) core

/-! ### The ratio guards -/

/-- `2·U ≤ 8V·(m+1)` if `U·64 ≤ R·V` and `16·R ≤ m`. -/
theorem ratio_guard_low (U V R m : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 64) (R*(V*one)))
    (hm : Γ ⊢[PRAAx] le (num 16*R) m) :
    Γ ⊢[PRAAx] le (two*(U*one)) ((V*num 8)*succ m) := by
  have h1 : Γ ⊢[PRAAx] le ((num 16*R)*V) (m*V) := mul_le_mul_right V hm
  ipra_le! with [reach, h1]

/-- `2·10U ≤ 16V·(m+1)` if `U·64 ≤ R·V` and `16·R ≤ m`. -/
theorem ratio_guard_high (U V R m : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 64) (R*(V*one)))
    (hm : Γ ⊢[PRAAx] le (num 16*R) m) :
    Γ ⊢[PRAAx] le (two*(U*num 10)) ((V*num 16)*succ m) := by
  have h1 : Γ ⊢[PRAAx] le ((num 16*R)*V) (m*V) := mul_le_mul_right V hm
  ipra_le! with [reach, h1]

#print axioms geometric_le_factorial
#print axioms geometric_le_factorial_floor
#print axioms geometric_factorial_step
#print axioms linear_le_dyadic
#print axioms anchor_factorial_guard
#print axioms ratio_guard_low
#print axioms ratio_guard_high

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsFactorial
