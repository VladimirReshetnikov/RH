import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredMollifierCap

/-! On an unmarked detector row, its original norm test pays the right
comparison for one pair of stored ordinary strip polynomials. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryUniformRightCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open RectangularGridIndex (at_index index)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters)
open TwistThetaGammaStripChart (factorHeight radius)
open TwistThetaOrdinaryRightGammaFactor (factorObservation)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredMollifierCap (indexed_mollifier_cap)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime storedPolynomials right_product_at_vertex)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRightGammaUniformWindow (frozenClockCap)
open TwistThetaStripGrid (denominator height imaginaryNumerator origin width)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 900000 in
/-- The original unmarked condition pays the stored right-edge comparison
at every indexed ordinate, including the two corners. -/
theorem right_product_of_unmarked (d q a g W s p₀ z Y b y : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le y (height Y b))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    let D := denominator b
    let B := imaginaryNumerator Y b y
    let point := GaussianSquareGrid.node (origin Y) D (width b) (index (width b) (width b) y)
    let P := storedPolynomials d t z Y C
    let G := factorObservation (binaryLength (accuracyDenominator t)) Y D one B
    Γ ⊢[PRAAx] distanceBounded (qmul (evaluate P.1 point) (evaluate P.2 point)) (qmul G G) (num 25) t ⋏
      lower G one (pw two (gammaExponent (factorHeight Y))) := by
  intro t C D B point P G
  let E := lowerTime t Y
  let T := upperTime t Y
  let k := frozenClockCap (binaryLength (accuracyDenominator t)) Y E T z
  have hE : Γ ⊢[PRAAx] le one E := by ipra_le! using [E, lowerTime]
  have hT : Γ ⊢[PRAAx] le two T := by ipra_le! using [T, upperTime]
  have wide : Γ ⊢[PRAAx] le (radius Y) (T+one) := by ipra_le! using [T, upperTime]
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have address := at_index (width b) (height Y b) (width b) y (le_refl (Γ := Γ) _) hy
  have cap : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (evaluate P.2 point) C one :=
    indexed_mollifier_cap d q a g W s p₀ z Y b (index (width b) (width b) y) E T k
      hq hW size large hE hT wide hb address.andE₁ clock₀ off
  exact right_product_at_vertex d t z Y b y C hd odd ht hb hy cap

#print axioms right_product_of_unmarked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryUniformRightCap
