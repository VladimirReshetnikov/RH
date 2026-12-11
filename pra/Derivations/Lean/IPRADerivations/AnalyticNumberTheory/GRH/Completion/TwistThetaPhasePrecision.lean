import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPhaseTransfer
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! One dyadic coefficient precision for the final detector time pays
the native phase approximation at all earlier widths and cutoffs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPhasePrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (rowError nativeData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPhaseTransfer (selected_theta_phase_transfer)
open TwistThetaRetainedPrimitiveData (data thetaParity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseCost (T : PTm n) : PTm n := num 4096*T*T*T*rowError
def phasePrecision (T : PTm n) : PTm n := binaryLength (phaseCost T)

/-- The phase clock chosen at the final time pays an inverse-time error
for all native theta prefixes at any preceding detector time. -/
theorem phase_radius_paid (T S s : PTm n) (shorter : Γ ⊢[PRAAx] le T S)
    (clock : Γ ⊢[PRAAx] le (phasePrecision S) s) :
    Γ ⊢[PRAAx] le ((two*(T*T)*rowError)*(num 2048*T)) (one*unit s) := by
  have monotone : Γ ⊢[PRAAx] le (phaseCost T) (phaseCost S) :=
    Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left (num 4096) shorter) shorter) shorter)
      (le_refl rowError)
  have reserve := (binary_length_correct (Γ := Γ) (phaseCost S)).andE₁
  exact le_congr (by unfold phaseCost; ipra_ring) (one_mul _).eqSymm
    (le_trans monotone (le_trans reserve (pw_le_pw_exp Common.one_le_two clock)))

/-- With the one scheduled early precision, both the native character
and its Möbius partner differ by at most `1/(2048*T)`, independent of
the coefficient prefix length or later native precision. -/
theorem selected_theta_phase_paid (Q o c s N r U V T S p z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hN : Γ ⊢[PRAAx] le one N)
    (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T) (scale : Γ ⊢[PRAAx] le V (T*U))
    (shorter : Γ ⊢[PRAAx] le T S) (clock : Γ ⊢[PRAAx] le (phasePrecision S) s) :
    let x := nativeData Q o c s
    let y := data Q o s
    let j := thetaParity Q o
    let D := num 2048*T
    Γ ⊢[PRAAx] distanceBounded (thetaSum rawCharacterBody N r U V j p x z) (thetaSum characterBody N r U V j p y z)
      one D ⋏ distanceBounded (thetaSum rawMobiusCharacterBody N r U V j p x z)
      (thetaSum mobiusCharacterBody N r U V j p y z) one D := by
  intro x y j D
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hT] using [D]
  have paid := phase_radius_paid T S s shorter clock
  ipra_rcases (selected_theta_phase_transfer Q o c s N r U V T p z hQ ho late hN hV scale) as ⟨first, second⟩
  exact .andI (distance_radius_mono _ _ _ _ _ _ (unit_positive s) hD paid first)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive s) hD paid second)

#print axioms phase_radius_paid
#print axioms selected_theta_phase_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPhasePrecision
