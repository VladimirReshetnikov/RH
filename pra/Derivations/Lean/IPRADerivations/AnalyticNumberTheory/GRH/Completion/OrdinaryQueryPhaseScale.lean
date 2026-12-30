import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseQuotient

/-! # Bounding the measured phase power at the actual grid scale

The determinant has denominator one. Its per-column bound uses the
square of the grid scale and the cyclic differences, leaving the
unused source power available in the scalar comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_power)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (embed bounded_embed_iff)
open RationalGraphColumns (gram_natural_bounds)
open RationalMatrixAlgebra (wellFormedRect_matMul)
open RationalScalarPowerGaussianEmbedding (power_embedding)
open RationalSupMetric (numeratorOf denominatorOf)

variable (u : GaussianWitness) (q : Request)

def phaseScale :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let z := TerminalGainCofinalSource.data s cutoffCoordinate t zero zero
  u.gridScale q * u.gridScale q * pw (two+two) z.placeCount

theorem phase_integer_scale (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let g := (u.phaseOrbit q).measuredGram s t (fieldDiscriminant s)
    let a := zabs (numeratorOf g)
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] (denominatorOf g ≐ one) ⋏ le one a ⋏
      le a (pw (u.phaseScale q) (u.phaseRank q)) := by
  intro s t g a
  let C := u.gridScale q
  let z := TerminalGainCofinalSource.data s cutoffCoordinate t zero zero
  let V := pw (two+two) z.placeCount
  have read : [q.supplyGuard q.tailOrder] ⊢[PRAAx]
      u.denominatorCap q (u.gridDivisor q) ≐ natCode (C*C*V) :=
    (multiply_congr (natCode_multiply C C)
      ((natCode_multiply one V).eqTrans (natCode_congr (one_mul V)))).eqTrans
      (natCode_multiply _ _)
  let d := u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)
  have inputs := u.phase_table_tests q hN
  have orbit := u.orbit_of_denominator q _ _ hN inputs
  have upper := d.measured_bound s t (fieldDiscriminant s) orbit
    (u.denominator_input_cap q _ _ hN inputs)
  exact gram_natural_bounds (wellFormedRect_matMul _ _ _ _ _) (u.phase_divisor_one q hN) read
    (.andI (d.measured_positive s t (fieldDiscriminant s) orbit) upper)

theorem phase_power_scale (e : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] bounded (embed (u.phasePower q e))
      (pw (u.phaseScale q) (e*u.phaseRank q)) one := by
  let s := q.movingInputs
  let g := (u.phaseOrbit q).measuredGram s (movingOrder q.tailOrder) (fieldDiscriminant s)
  let r := u.phaseRank q
  let b := u.phaseScale q
  have h := u.phase_integer_scale q hN
  have raw : [q.supplyGuard q.tailOrder] ⊢[PRAAx] bounded (embed g) (pw b r) one := by
    apply (bounded_embed_iff g _ (le_refl one)).iffMpr
    exact le_congr (Common.mul_one_right' _) ((Common.mul_one_right' _).eqTrans
      (congrMul (.eqRefl _) h.andE₁.eqSymm)) h.andE₂.andE₂
  exact bound_congr (power_embedding g e).eqSymm
    ((pw_pow b r e).eqTrans (congrAp2 powF (mul_comm r e) (.eqRefl _))) (pw_base_one e)
    (bounded_power _ _ _ e (le_refl one) raw)

#print axioms phase_integer_scale
#print axioms phase_power_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
