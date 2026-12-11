import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCompactPoisson

/-! The native Gauss multiplier for an inducing primitive character has the
required energy at every sufficiently late phase clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedGaussClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNormSquareTransport (value)
open GaussianRationalSyntheticDivision (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RationalGaussianEmbedding (embed)
open RawExponentTableProgram (totientT)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces)
open TwistThetaGaussNorm (gauss_norm_square normBudget)
open TwistThetaGaussUnitEnergy (gaussSum)
open TwistThetaOrdinaryCompactPoisson (energy_of_unit_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One bit count pays both root separations and the requested output
denominator. The coefficient and transform phases may advance independently. -/
def energyBits (q d D : PTm n) : PTm n :=
  separationPrecision (totientT q)+separationPrecision (q*d)+binaryLength (normBudget q d*D)

/-- The same conclusion holds for either Fourier orientation and for
the even branch, since the respective unit factors preserve energy. -/
theorem rotated_energy (Q target d c p D rotation : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hD : Γ ⊢[PRAAx] le one D) (hrot : Γ ⊢[PRAAx] value rotation ≐ qone) :
    let q := conductor Q target
    let P := q*d
    let s := energyBits q d D
    (Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) → (Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) →
    (Γ ⊢[PRAAx] distanceBounded (value (qmul rotation (gaussSum q (primitiveOrdinal Q target) d c p)))
      (embed (fraction P one)) one D) := by
  intro q P s hc hp
  let G := gaussSum q (primitiveOrdinal Q target) d c p
  let H := totientT P
  let a := separationPrecision (totientT q)
  let b := separationPrecision P
  let e := binaryLength (normBudget q d*D)
  have hs : Γ ⊢[PRAAx] le a s := le_trans (le_add_right a b) (le_add_right (a+b) e)
  have hFull : Γ ⊢[PRAAx] le b s := le_trans (le_add_left b a) (le_add_right (a+b) e)
  have raw := gauss_norm_square Q target d c p s hQ ht hd odd hcop hs hFull hp hc
  have hq := (selected_induces Q target hQ ht).andE₁
  have hP := Common.one_le_mul q d hq (le_trans Common.one_le_two hd.andE₁)
  have hH := Common.one_le_of_pos (phi_pos (Common.pos_of_one_le hP))
  have hU := unit_positive (Γ := Γ) s
  have units : Γ ⊢[PRAAx] le (normBudget q d*D) (unit s) :=
    le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone (le_add_left e (a+b)))
  have paid : Γ ⊢[PRAAx] le (normBudget q d*D) (one*(H*unit s)) := by
    have extended := le_congr (one_mul (unit s)) (.eqRefl _) (mul_le_mul_right (unit s) hH)
    exact le_trans units (le_congr (.eqRefl _) (one_mul (H*unit s)).eqSymm extended)
  have near := distance_radius_mono _ _ _ _ _ _
    (Common.one_le_mul H (unit s) hH hU) hD paid raw
  exact distance_congr (energy_of_unit_factor rotation G hrot).eqSymm
    (GaussianEulerDecayOrder.fraction_embedding P one (le_refl one)).eqSymm (.eqRefl _) (.eqRefl _) near

#print axioms rotated_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedGaussClock
