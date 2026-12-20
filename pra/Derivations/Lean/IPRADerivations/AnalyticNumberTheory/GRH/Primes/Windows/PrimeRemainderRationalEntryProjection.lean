import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusLowerBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCardinality

/-! Transport the actual residue-weighted variable Euler row to the
normalized switched character observation at the same pair of exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open PrimeRemainderDirectTwistedColumn (normalizedSignedColumn normalized_signed_column_comparison signedColumn twistCost)
open PrimeRemainderHarmonicBound (twistedResidue)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (entryWeight)
open GaussianRationalLowerBounds (reciprocal_radius)
open RetainedCharacterCardinality (augmented_count_eq_totient)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal residue filter at a variable strict-right root rate
matches the normalized switched character row after the phase payment. -/
theorem residue_row_against_observed (q d p l K b m t s E : PTm n)
    (ht : Γ ⊢[PRAAx] le one t)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q s)) p)
    (hE : Γ ⊢[PRAAx] bounded (entryWeight l K (b+m) b t) E one) :
    let W := entryWeight l K (b+m) b t
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint (twistedResidue d q t) one) W)
      (qmul W (qmul (meanFactor q) (signedColumn q d p t))) (E*(twistCost+two)) (unit s) := by
  intro W
  let C := signedColumn q d p t
  let B := radiusPoint (twistedResidue d q t) one
  let N := normalizedSignedColumn q d p t
  let H := phi q
  let D := unit s
  have hD : Γ ⊢[PRAAx] le one D := unit_positive s
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have factor : Γ ⊢[PRAAx] radiusPoint one (succ (count q)) ≐ meanFactor q :=
    (radius_congr (.eqRefl one) (augmented_count_eq_totient q hq)).eqTrans (reciprocal_radius hH (le_refl one)).eqSymm
  have read : Γ ⊢[PRAAx] N ≐ qmul (meanFactor q) C := qmul_congr factor (.eqRefl C)
  have close : Γ ⊢[PRAAx] distanceBounded N B (twistCost+two) D :=
    normalized_signed_column_comparison q d p t s ht hq hd ho hc hp hr
  exact distance_congr (qmul_commutative W B) (qmul_congr (.eqRefl W) read) (.eqRefl _) (.eqRefl D)
    (distance_mul_left_one hD hE (distance_symmetric N B (twistCost+two) D hD close))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryProjection
