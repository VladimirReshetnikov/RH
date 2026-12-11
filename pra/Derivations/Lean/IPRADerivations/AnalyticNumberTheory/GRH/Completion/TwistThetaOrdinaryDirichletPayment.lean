import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTruncationGrid

/-! Pay the exact Legendre tail at the cubic detector cutoff.
The width exponent absorbs the elementary Legendre prefix radius. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistCharacterPowerBound (dyadicExponent dyadic_guards)
open TwistThetaOrdinaryDirichletCofinal (cost)
open TwistThetaOrdinaryDirichletTarget (quarterIndex quarter_band)
open TwistThetaPrimePrefixRadius (radius)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_le_reflect (a b : PTm n) (h : Γ ⊢[PRAAx] le (a*a) (b*b)) :
    Γ ⊢[PRAAx] le a b := by
  ipra_rcases lt_or_le b a as larger | small with [h]
  · have ha := le_trans (Common.one_le_succ b) larger
    have h₁ := mul_le_mul_right b (le_of_lt larger)
    have h₂ := Order.mul_lt_mul_left ha larger
    exact le_lt_absurd _ h (lt_of_le_of_lt h₁ h₂)
  · exact small

private theorem dyadic_le_reflect (a b : PTm n) (h : Γ ⊢[PRAAx] le (unit a) (unit b)) :
    Γ ⊢[PRAAx] le a b := by
  ipra_rcases lt_or_le b a as larger | small with [h]
  · have h1 := unit_positive (Γ := (lt b a :: Γ)) b
    have step : (lt b a :: Γ) ⊢[PRAAx] lt (unit b) (unit (succ b)) :=
      le_congr (succ_eq_add_one _).eqSymm ((pw_succ two b).eqTrans (by unfold unit; ipra_ring)).eqSymm
        (add_le_add₂ (le_refl (unit b)) h1)
    exact le_lt_absurd _ h (lt_of_lt_of_le step (unit_monotone larger))
  · exact small

private theorem logarithmic_cap (d X k : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le one X)
    (size : Γ ⊢[PRAAx] le d (pw X (two*k))) :
    Γ ⊢[PRAAx] le (dyadicExponent d+two) (two*(k+one)*X) := by
  let ℓ := binaryLength X
  have hd' := (dyadic_guards d (Common.pos_of_one_le hd)).andE₁
  have hℓ := binary_length_correct (Γ := Γ) X
  have pow : Γ ⊢[PRAAx] le (pw X (two*k)) (unit (two*k*ℓ)) :=
    le_congr (.eqRefl _) ((pw_pow two ℓ (two*k)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
      (pw_le_pw (two*k) hℓ.andE₁)
  have log := dyadic_le_reflect (dyadicExponent d) (two*k*ℓ) (le_trans hd' (le_trans size pow))
  have grow := add_le_add₂ (mul_le_mul_left (two*k) hℓ.andE₂) (mul_le_mul_left two hX)
  exact le_trans (add_le_add₂ log (le_refl two))
    (le_congr (by ipra_ring) (by ipra_ring) grow)

/-- The lower edge of the base-four shell already exceeds the cubic
cutoff divided by four. -/
theorem cubic_cutoff_height (N t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t)
    (cutoff : Γ ⊢[PRAAx] le (coefficientCutoff t) N) :
    Γ ⊢[PRAAx] le (num 4096*(t*t*t)) (unit (two*quarterIndex N)) := by
  let u := quarterIndex N
  have hcut : Γ ⊢[PRAAx] le one (coefficientCutoff t) := by ipra_pos with [ht] using [coefficientCutoff]
  have nPos := le_trans hcut cutoff
  have band := (quarter_band N nPos).andE₂
  have e : Γ ⊢[PRAAx] unit (two*succ u) ≐ num 4*unit (two*u) :=
    (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans
      ((pw_add two two (two*u)).eqTrans (congrMul (pw_numeral 2 2) (.eqRefl _)))
  have cover := le_trans cutoff (le_congr (.eqRefl _) e band)
  exact Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 4 : PTm n) by ipra_le!)
      (le_congr (by unfold coefficientCutoff; ipra_ring) (.eqRefl _) cover)

/-- With width X, the time X^k, and a prime of conductor at most its
square, the native cubic cutoff pays every Legendre shell to precision D. -/
theorem cubic_tail_payment (N d X k h D : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le one X)
    (hk : Γ ⊢[PRAAx] le (num 16) k)
    (size : Γ ⊢[PRAAx] le d (pw X (two*k)))
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*h)) X)
    (precision : Γ ⊢[PRAAx] le D (pw X (num 6)))
    (cutoff : Γ ⊢[PRAAx] le (coefficientCutoff (pw X k)) N) :
    Γ ⊢[PRAAx] le ((num 4*cost d h)*D) (unit (quarterIndex N)) := by
  let t := pw X k
  let u := quarterIndex N
  let L := dyadicExponent d+two
  let B := isqrt d+one
  let H := num 12+num 9*h
  let A := (num 4*cost d h)*D
  have ht := pw_one_le hX k
  have ht₂ : Γ ⊢[PRAAx] pw X (two*k) ≐ t*t := Common.pw_double X k
  have sq := square_le_reflect (isqrt d) t (le_trans (isqrt_le d) (le_congr (.eqRefl _) ht₂ size))
  have sqrt : Γ ⊢[PRAAx] le B (two*t) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ sq ht)
  have hLog := logarithmic_cap d X k hd hX size
  have hH : Γ ⊢[PRAAx] le (L*H) (X*X) :=
    le_trans (le_congr (.eqRefl _) (by dsimp only [H]; ipra_ring) (mul_le_mul_right H hLog))
      (mul_le_mul_right X heightRoom)
  have weight := Common.mul_le_mul hH precision
  have wEq : Γ ⊢[PRAAx] (X*X)*pw X (num 6) ≐ pw X (num 8) :=
    ((congrMul (Common.pw_two X).eqSymm (.eqRefl _)).eqTrans (pw_add X two (num 6)).eqSymm).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl X))
  have weighted : Γ ⊢[PRAAx] le A (num 16*t*pw X (num 8)) :=
    le_congr (by dsimp only [A,cost,radius,L,H,B]; ipra_ring) (by ipra_ring)
      (mul_le_mul_left (num 8) (Common.mul_le_mul sqrt (le_congr (.eqRefl _) wEq weight)))
  have rise := pw_le_pw_exp hX hk
  have bigSquare : Γ ⊢[PRAAx] le (pw X (num 8)*pw X (num 8)) t :=
    le_congr ((congrAp2 powF (by ipra_ring) (.eqRefl X)).eqTrans (pw_add X (num 8) (num 8))) (.eqRefl _) rise
  have small : Γ ⊢[PRAAx] le (A*A) (num 256*(t*t*t)) :=
    le_trans (Common.mul_le_mul weighted weighted)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 256*(t*t)) bigSquare))
  have big := cubic_cutoff_height N t ht cutoff
  have hi := le_trans small (le_trans
    (le_of_eq_add (d := num 3840*(t*t*t)) (by ipra_ring)) big)
  exact square_le_reflect A (unit u)
    (le_congr (.eqRefl _) (Common.pw_double two u) hi)

#print axioms cubic_tail_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletPayment
