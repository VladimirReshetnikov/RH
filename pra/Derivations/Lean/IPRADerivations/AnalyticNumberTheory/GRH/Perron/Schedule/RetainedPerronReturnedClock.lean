import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedPayments
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourValueTransfer
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! Choose an original Euler stage that also pays the returned-root window. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronReturnedClock

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QuarticTaylorBudgets (strictBinaryLength)
open RationalClosure (succ_le_two_pow)
open RetainedPerronMixedPayments (closingHeight heightScale coefficientCap observationFloor)
open RetainedPerronMixedGeometry (closing_geometry_guards)
open RetainedPrimePowerEulerName (shell)
open RetainedRightContourValueTransfer (valueClock weightNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem length_of_bound {a i : PTm n} (bound : Γ ⊢[PRAAx] le a (unit i)) :
    Γ ⊢[PRAAx] le (binaryLength a) i :=
  GaussianRootScheduleOrder.binary_length_le_of_le_pow a i bound

private theorem coefficient_at_double (u : PTm n) :
    Γ ⊢[PRAAx] le (coefficientCap (two*u)) (unit (u+num 11)) := by
  have length : Γ ⊢[PRAAx] le (binaryLength (dyadic (shell (two*u)))) (two*shell (two*u)) :=
    length_of_bound (le_refl _)
  dsimp only [shell] at length
  have pow : Γ ⊢[PRAAx] pw two u*num 2048 ≐ unit (u+num 11) := (pw_add_numeral 2 11 u).eqSymm
  refine le_congr (.eqRefl _) pow ?_
  dsimp only [coefficientCap, shell]
  ipra_le 65 * sl length + 2048 * sl (succ_le_two_pow (Γ := Γ) u) + 1788 * 𝔞 u + 1398

private def windowScale (b y h v : PTm n) : PTm n :=
  two*heightScale b v*weightNumerator y h

private theorem value_clock_at_double (b y h v u H K : PTm n)
    (hH : Γ ⊢[PRAAx] le H (K*closingHeight b (two*u) v))
    (hu : Γ ⊢[PRAAx] le (v+binaryLength (K*windowScale b y h v+two)+num 13) u) :
    Γ ⊢[PRAAx] le (succ (succ (valueClock v y h H))) (two*u) := by
  let F := K*windowScale b y h v; let B := binaryLength (F+two)
  let T := two*H*weightNumerator y h; let C := unit (u+num 11)
  have t : Γ ⊢[PRAAx] le T (F*C) := le_trans
    (le_congr (by dsimp only [T]; ipra_ring) (by dsimp only [F, windowScale, closingHeight]; ipra_ring)
      (mul_le_mul_right (two*weightNumerator y h) hH))
    (mul_le_mul_left F (coefficient_at_double u))
  have wider : Γ ⊢[PRAAx] le (two+monus T one) ((F+two)*C) := by
    dsimp only [C] at t ⊢
    ipra_le sl (Common.monus_le_self T one) + sl t + 2 * sl (unit_positive (Γ := Γ) (u+num 11))
  have len : Γ ⊢[PRAAx] le (strictBinaryLength T) (B+(u+num 11)) := length_of_bound
    (le_trans wider (le_congr (.eqRefl _) (pw_add two B (u+num 11)).eqSymm
      (mul_le_mul_right C (binary_length_correct (F+two)).andE₁)))
  dsimp only [T, B, F] at len; dsimp only [valueClock]
  ipra_le sl len + sl hu

/-- A doubled index leaves enough logarithmic reserve for the weighted
returned-root window while the physical height grows with the cutoff. -/
def returnedObservation (b y h v : PTm n) : PTm n :=
  two*(observationFloor b y h v+(v+binaryLength (windowScale b y h v+two)+num 13))

theorem returned_observation_paid (b y h v : PTm n) :
    let s := returnedObservation b y h v
    let H := closingHeight b s v
    Γ ⊢[PRAAx] le (observationFloor b y h v) s ⋏ le (succ (succ (valueClock v y h H))) s := by
  let A := observationFloor b y h v; let F := windowScale b y h v
  let u := A+(v+binaryLength (F+two)+num 13)
  have length : Γ ⊢[PRAAx] binaryLength (F+two) ≐ binaryLength (one*F+two) := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [congrAdd (one_mul F).eqSymm (.eqRefl two)]
      using [GaussianRootSchedule.subst_binaryLength]
  exact .andI
    (by change Γ ⊢[PRAAx] le A (two*u); dsimp only [u]; ipra_le 𝔞 A + 2 * (𝔞 v + 𝔞 (binaryLength (F+two)) + 13))
    (value_clock_at_double b y h v u (closingHeight b (two*u) v) one (by ipra_le 0)
      (by change Γ ⊢[PRAAx] le (v+binaryLength (one*F+two)+num 13) u; dsimp only [u]; ipra_le 𝔞 A with natEq length))

/-- Pay the returned-root clock on the full unit band above the selected
closing width, on the same original Euler stage used by the marked cutoffs. -/
def returnedMarkedObservation (b y h v : PTm n) : PTm n :=
  two*(observationFloor b y h v+(v+binaryLength (two*windowScale b y h v+two)+num 13))

theorem returned_marked_observation_paid (b y h v : PTm n) :
    let s := returnedMarkedObservation b y h v
    let H := succ (closingHeight b s v)
    Γ ⊢[PRAAx] le (observationFloor b y h v) s ⋏ le (succ (succ (valueClock v y h H))) s := by
  let A := observationFloor b y h v; let R := v+binaryLength (two*windowScale b y h v+two)+num 13
  let u := A+R; let M := closingHeight b (two*u) v
  exact .andI (by change Γ ⊢[PRAAx] le A (two*u); dsimp only [u]; ipra_le 𝔞 A + 2 * 𝔞 R)
    (value_clock_at_double b y h v u (succ M) two
      (by dsimp only [M]; ipra_le sl (closing_geometry_guards (Γ := Γ) b (two*u) v).andE₁ + 1) (le_add_left R A))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronReturnedClock
