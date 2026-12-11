import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTimedMoment

/-! The original time-scaled theta pair has the native reciprocal order for its
square or nonsquare branch, with each Gaussian coefficient at its own clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalPairOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianEulerPositiveScalingConstant (inverseF)
open GaussianNameArithmetic (multiplyF)
open TwistThetaOriginalCoefficients (originalBody originalData original_weight_bound)
open TwistThetaOriginalGaussian (piClock weightCutoff)
open TwistThetaGaussianSchedule (piNumerator piDenominator)
open TwistThetaGaussianEnvelope (weightNumerator weightDenominator)
open TwistThetaPairOrder (normalized_orders_of_weights reciprocalData)
open TwistThetaTimedMoment (timed_pair_bound)
open TwistThetaCharacterFold (pairWeight)
open TwistReflectedJacobiBound (magnitude)
open TwistOddPartSquare (oddPart)
open TwistSquarePairIndex (leftIndex rightIndex squareBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A single flattened row of the original time-scaled moment has a
rational norm bound and the corresponding native reciprocal order in
each branch. -/
theorem original_pair_order (f : PTm 2) (N T s U V j p x z k : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (leftCoeff : Γ ⊢[PRAAx] bounded (inst2 f (quo s N) x) one one)
    (rightCoeff : Γ ⊢[PRAAx] bounded (inst2 f (rem s N) x) one one) :
    let a := leftIndex N s
    let b := rightIndex N s
    let tₐ := piClock (a*U) z p
    let tᵦ := piClock (b*U) z p
    let Kₐ := weightCutoff (a*U) z p
    let Kᵦ := weightCutoff (b*U) z p
    let Cₐ := weightNumerator (a*U) V (piNumerator tₐ) (piDenominator tₐ) j Kₐ
    let Dₐ := weightDenominator (a*U) V (piNumerator tₐ) (piDenominator tₐ) j Kₐ
    let Cᵦ := weightNumerator (b*U) V (piNumerator tᵦ) (piDenominator tᵦ) j Kᵦ
    let Dᵦ := weightDenominator (b*U) V (piNumerator tᵦ) (piDenominator tᵦ) j Kᵦ
    let P := magnitude (T*T) (oddPart (a*b))
    let R := U*(P*Cₐ*Cᵦ)
    let D := V*(Dₐ*Dᵦ)
    let L := two*succ (two*k)
    let term := qmul (radiusPoint U V)
      (pairWeight (originalBody f) N (T*T) s (originalData U V j p x z))
    Γ ⊢[PRAAx] le one D ⋏ bounded term R D ⋏
      (((squareBit N s ≐ one) ⟶
        realOrder constantF (multiplyF inverseF inverseF)
          (radiusPoint R (T*T*D)) (reciprocalData k (k+two) U V a b)) ⋏
      ((squareBit N s ≐ zero) ⟶
        realOrder constantF (multiplyF inverseF inverseF)
          (radiusPoint R (L*(T*T)*D)) (reciprocalData k (succ (two*k)) U V a b))) := by
  intro a b tₐ tᵦ Kₐ Kᵦ Cₐ Dₐ Cᵦ Dᵦ P R D L term
  ipra_rcases (original_weight_bound f (quo s N) U V j p x z hV hj leftCoeff) as
    ⟨leftDen, leftUnit, leftSquare, leftBound⟩
  ipra_rcases (original_weight_bound f (rem s N) U V j p x z hV hj rightCoeff) as
    ⟨rightDen, rightUnit, rightSquare, rightBound⟩
  have hD : Γ ⊢[PRAAx] le one D :=
    Common.one_le_mul V (Dₐ*Dᵦ) hV (Common.one_le_mul Dₐ Dᵦ leftDen rightDen)
  have raw : Γ ⊢[PRAAx] bounded term (U*P*Cₐ*Cᵦ) (V*Dₐ*Dᵦ) :=
    timed_pair_bound (originalBody f) N (T*T) s (originalData U V j p x z)
      U V Cₐ Dₐ Cᵦ Dᵦ hV leftDen rightDen leftBound rightBound
  have norm : Γ ⊢[PRAAx] bounded term R D :=
    bound_congr (.eqRefl _) (by dsimp only [R]; ipra_ring) (by dsimp only [D]; ipra_ring) raw
  have order := normalized_orders_of_weights T a b k U V Cₐ Dₐ Cᵦ Dᵦ
    (Common.one_le_succ (quo s N)) (Common.one_le_succ (rem s N)) hk hV scale
    (.andI leftDen (.andI leftUnit leftSquare)) (.andI rightDen (.andI rightUnit rightSquare))
  exact .andI hD (.andI norm order)

#print axioms original_pair_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalPairOrder
