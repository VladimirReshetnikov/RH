import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMollifierHighPart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripTimePhase
import IPRADerivations.Core.BinderTactics

/-! The original high-time strip mollifier has a uniform native cap.
The grid writes the integrand as theta times time times a contracted
observation of the original power at parameter `s-1`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierHigh

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr)
open TwistThetaRightPhase (gridPhase gridData grid_phase_at rawPhase subst_gridData)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightDirichletPrefix (amplitudeCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At every address of the actual suffix the literal phase stays in the unit
ball and pays the same error to the original uncontracted power. -/
theorem high_phase_at (p w R B V i : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hV : Γ ⊢[PRAAx] le one V) (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) :
    let t := succ (V+i)
    let phase := inst2 gridPhase (V+i) (gridData p w B V)
    Γ ⊢[PRAAx] bounded phase one one ⋏ distanceBounded (rawPhase p w B t V) phase (num 8) (unit p) := by
  intro t phase
  have ht : Γ ⊢[PRAAx] le V t := le_trans (le_add_right V i) (le_succ_self (V+i))
  have hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B t V :=
    .andI hR.andE₁ (.andI (Common.one_le_succ (V+i)) hV)
  have check := TwistThetaStripTimePhase.phase_bounds p w R B t V hR hs (.orI₁ (.andI right ht))
  have read := grid_phase_at (Γ := Γ) p w B V (V+i)
  exact .andI (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) check.andE₁)
    (distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _) check.andE₂)

/-- The bound is uniform in the time endpoint and in the imaginary part of the
native exponent. The observation error is separate in `high_phase_at`. -/
theorem high_mollifier_bound (f : PTm 2) (L N d V j p x z C q w R B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (amp : Γ ⊢[PRAAx] amplitudeCap f N x C)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (mollifierGrid f gridPhase V L N d V j p x z (gridData q w B V)) (C+C) one := by
  apply TwistThetaMollifierHighPart.mollifier_high_bound_on f gridPhase L N d V j p x z
    (gridData q w B V) C hN hV hj amp
  unfold TwistThetaAmplitudes.unitAmplitudes
  ipra_enter [_hi] with [hR, hV, right]
    using [subst_inst2, subst_gridData, subst_re, GaussianEulerUpperPowerCoefficients.subst_source]
  ipra_scope i sh Δ shifting [q,w,R,B,V]
  exact bound_congr (inst2_offB_pair gridPhase i V' (gridData q' w' B' V')).eqSymm (.eqRefl _) (.eqRefl _)
    (high_phase_at q' w' R' B' V' i hR hV right).andE₁

#print axioms high_mollifier_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierHigh
