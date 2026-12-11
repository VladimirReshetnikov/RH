import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimeFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterIntegralAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedPhaseOrdinateRecoding
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.Core.OrderTactics

/-! The actual dyadic root weight used by the factorial Euler factors
at a strict-right real coordinate is bounded above by the reciprocal. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerRealWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (ofGaussian_canonical qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (qone bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (count)
open ChangedLevelPrimeFactor (primeSample)
open ComplexQuarticVariation (weight weightedPhase weight_bound)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorCommonHead (unitSample)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weight_reciprocal_bound (K a b N : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] bounded (weight K a b N) one N := by
  have clear := RawCharacterRightStripTail.power_weight one K a b N hb
    (le_congr (one_mul b).eqSymm (.eqRefl _) ha) hN
  have left : Γ ⊢[PRAAx] rootWeight K a b N*N ≐ pw N one*rootWeight K a b N :=
    (mul_comm _ _).eqTrans (congrMul (pw_one N).eqSymm (.eqRefl _))
  exact bounded_radius_mono _ _ _ _ _ (unit_positive K) hN
    (le_congr left.eqSymm (one_mul _).eqSymm clear) (weight_bound K a b N)

/-- At zero ordinate the existing sample is exactly one for every
positive denominator of the ordinate. -/
theorem phase_at_real (p b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ComplexPhase.sample p N zero zero b ≐ qone := by
  have orig := RetainedPhaseOrdinateRecoding.sample_scaled p N zero zero one b (le_refl one) hb
  have red : Γ ⊢[PRAAx]
      ComplexPhase.sample p N (zero*b) (zero*b) (one*b) ≐ ComplexPhase.sample p N zero zero b := by
    ipra_congr (ComplexPhase.sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl N, zero_mul _, zero_mul _, one_mul _] using [ComplexPhase.subst_sample]
  exact (orig.eqTrans red).eqSymm.eqTrans (RawCharacterIntegralAnchor.zero_ordinate_phase p N)

theorem weighted_phase_at_real (K p a b den N : PTm n) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] weightedPhase K p a b zero zero den N ≐ weight K a b N :=
  (qmul_congr (.eqRefl _) (phase_at_real p den N hden)).eqTrans
    (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K)))

theorem retained_weight_at_real (q o c K p a b den N : PTm n)
    (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] primeSample q o c K p N a b zero zero den ≐
      qmul (ChangedLevelCharacterSamples.sample q o c N) (weight K a b N) :=
  qmul_congr (.eqRefl _) (weighted_phase_at_real K p a b den N hden)

/-- The precision for half-unit character slack suffices for all
retained real-axis prime samples. -/
theorem retained_weight_bound (q o c K p a b den N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock one) c)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (primeSample q o c K p N a b zero zero den) (num 3) (two*N) := by
  have char := RetainedCharacterDyadicRadius.sample_bound q o c N one (Common.pos_of_one_le hq) ho hc
  have clock : Γ ⊢[PRAAx] unit one ≐ two := pw_one two
  have charBound : Γ ⊢[PRAAx] bounded (ChangedLevelCharacterSamples.sample q o c N) (num 3) two :=
    bound_congr (.eqRefl _) ((congrAdd clock (.eqRefl one)).eqTrans (by ipra_ring)) clock char
  exact bound_congr (retained_weight_at_real q o c K p a b den N hden).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ Common.one_le_two hN charBound
      (weight_reciprocal_bound K a b N hN hb ha))

theorem principal_weight_bound (q K p a b den N : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (unitDirichletRow q K p N a b zero zero den) one N := by
  have unitBound : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have row : Γ ⊢[PRAAx] unitDirichletRow q K p N a b zero zero den ≐ qmul (unitSample q N) (weight K a b N) :=
    qmul_congr (.eqRefl _) (weighted_phase_at_real K p a b den N hden)
  exact bound_congr row.eqSymm (one_mul one) (one_mul N)
    (bounded_product _ _ _ _ _ _ (le_refl one) hN unitBound (weight_reciprocal_bound K a b N hN hb ha))

#print axioms retained_weight_bound
#print axioms principal_weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerRealWeight
