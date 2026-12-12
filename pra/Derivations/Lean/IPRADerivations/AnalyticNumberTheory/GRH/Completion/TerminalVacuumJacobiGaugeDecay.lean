import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDyadicDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWaveRange

/-! A direct geometric envelope on the actual damped holomorphic rows.
It is uniform in both signed period coordinates and leaves exponential
reserve for polynomial frequency weights. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeDecay

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerDecayMesh (observation)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product_one_right)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare radialCorrection holomorphicIndex)
open TerminalVacuumJacobiGaugeSamples (denominator denominator_positive holomorphicSample)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiSummand (wave phaseOrder order_positive)
open TerminalVacuumJacobiWaveRange (lower_argument)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "C" => pw (num 3) (num 8)

def rowCap : PTm n := num 6*C
ipra_subst rowCap [pw]

private theorem row_time (back : Bool) (N c e H j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (scale : Γ ⊢[PRAAx] le e c)
    (hj : Γ ⊢[PRAAx] le (num 8) j) :
    Γ ⊢[PRAAx] le ((num 6*j)*denominator N e) (c*radialSquare N H b (mode back N b j)) := by
  let P := two*N
  let k := pred j
  let i := mode back N b j
  let W := zabs (wave N b i)
  have hj₂ : Γ ⊢[PRAAx] le two j := le_trans (by ipra_le!) hj
  have jr : Γ ⊢[PRAAx] succ k ≐ j :=
    (Common.pos_of_one_le' j (le_trans Common.one_le_two hj₂)).eqSymm
  have near := le_congr (.eqRefl (num 8)) jr.eqSymm hj
  have hk : Γ ⊢[PRAAx] le (num 7) k := by ipra_le sl near
  have thr : Γ ⊢[PRAAx] le (num 6*succ k) (k*k) := by
    ipra_le (𝔞 k+1)*sl hk+1
  have atJ := le_congr (congrMul (.eqRefl (num 6)) jr) (.eqRefl _) thr
  have x := lower_argument back N j b hN hj₂
  have sq : Γ ⊢[PRAAx] le ((k*P)*(k*P)) (W*W) := Common.mul_le_mul x x
  change Γ ⊢[PRAAx] le ((num 6*j)*(e*(P*P))) (c*(W*W+radialCorrection H b))
  ipra_le 𝔞 e*(𝔞 P)^2*sl atJ+(𝔞 k)^2*(𝔞 P)^2*sl scale+
    𝔞 c*sl sq+𝔞 c*𝔞(radialCorrection H b)

/-- Decay of the actual Gaussian component at a centered Fourier mode. -/
theorem radial_decay (back : Bool) (q N c e H j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hj : Γ ⊢[PRAAx] le (num 8) j) (late : Γ ⊢[PRAAx] le (num 6*j) q) :
    Γ ⊢[PRAAx] bounded (observation (c*radialSquare N H b (mode back N b j)) (denominator N e) q)
      (num 3) (unit (num 6*j)) := by
  let i := mode back N b j
  let R := num 6*j
  let D := denominator N e
  have hD := denominator_positive N e hN he
  have obs := decay_at R (c*radialSquare N H b i) D q hD (row_time back N c e H j b hN scale hj)
  have hR := unit_positive (Γ := Γ) R
  have paid : Γ ⊢[PRAAx] le ((unit q+two*unit R)*unit R) (num 3*(unit R*unit q)) := by
    ipra_le 2*𝔞(unit R)*sl (unit_monotone late)
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ hR (unit_positive q)) hR paid obs

/-- A single original holomorphic row has an inverse exponential norm
bound, including the finite observation error at the paid clock. -/
theorem sample_decay (back : Bool) (p q N c e H j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hj : Γ ⊢[PRAAx] le (num 8) j) (late : Γ ⊢[PRAAx] le (num 6*j) q) :
    Γ ⊢[PRAAx] bounded (holomorphicSample p q N c e H a b (mode back N b j))
      (num 3*C) (unit (num 6*j)) := by
  let O := phaseOrder N
  let r := remainder (holomorphicIndex N a b (mode back N b j)) O
  have hO := order_positive N hN
  exact bounded_product_one_right (unit_positive (num 6*j))
    (radial_decay back q N c e H j b hN he scale hj late)
    (root_sample_bounded p O r hO (le_of_lt (remainder_range _ _ hO)))

/-- An exponential reserve remains after a nonnegative scalar frequency
weight has been applied to a signed mode. This includes quadratic
weights once they meet the displayed envelope. -/
theorem weighted_sample_decay (back : Bool) (p q N c e H j w : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hj : Γ ⊢[PRAAx] le (num 8) j) (late : Γ ⊢[PRAAx] le (num 6*j) q)
    (hw : Γ ⊢[PRAAx] le w (unit (num 3*j))) :
    Γ ⊢[PRAAx] bounded
      (qmul (radiusPoint w one) (holomorphicSample p q N c e H a b (mode back N b j)))
      (num 3*C) (unit (num 3*j)) := by
  let R := num 3*j
  have hR := unit_positive (Γ := Γ) R
  have h := sample_decay back p q N c e H j a b hN he scale hj late
  have prod := bounded_product_one_left (unit_positive (num 6*j)) (radius_bounded w one (le_refl one)) h
  have dbl : Γ ⊢[PRAAx] unit (num 6*j) ≐ unit R*unit R :=
    (congrAp2 powF (by unfold R; ipra_ring : Γ ⊢[PRAAx] num 6*j ≐ R+R) (.eqRefl two)).eqTrans (pw_add two R R)
  have paid : Γ ⊢[PRAAx] le ((w*(num 3*C))*unit R) ((num 3*C)*unit (num 6*j)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) dbl.eqSymm) (by ipra_le 3*𝔞(C)*𝔞(unit R)*sl hw)
  exact bounded_radius_mono _ _ _ _ _ (unit_positive (num 6*j)) hR paid prod

#print axioms sample_decay
#print axioms radial_decay
#print axioms weighted_sample_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeDecay
