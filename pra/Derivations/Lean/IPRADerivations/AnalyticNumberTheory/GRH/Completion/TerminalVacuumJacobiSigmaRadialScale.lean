import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSimpleZero

/-! Common rescaling preserves a radial name even though the
cutoff and the sample budget depend on its unreduced numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRadialScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open GaussianEulerDecayMesh (observation subst_observation observation_rescale)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiTransitionName (radialData radial_name budget against_radial_name subst_radialData subst_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sample_scale (q R S A B F c e : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hF : Γ ⊢[PRAAx] le one F) (he : Γ ⊢[PRAAx] le one e)
    (ha : Γ ⊢[PRAAx] A ≐ R*F) (hb : Γ ⊢[PRAAx] B ≐ S*F) :
    Γ ⊢[PRAAx] observation (c*B) (e*A) q ≐ observation (c*S) (e*R) q := by
  refine .eqTrans ?_ (observation_rescale (c*S) (e*R) F q (Common.one_le_mul _ _ he hR) hF)
  ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3)
    with [(congrMul (.eqRefl c) hb).eqTrans (mul_assoc _ _ _).eqSymm,
      (congrMul (.eqRefl e) ha).eqTrans (mul_assoc _ _ _).eqSymm,.eqRefl q] using [subst_observation]

theorem radial_scale (d R S A B F : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hR : Γ ⊢[PRAAx] le one R) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] A ≐ R*F) (hb : Γ ⊢[PRAAx] B ≐ S*F) :
    Γ ⊢[PRAAx] crossEquivalent tF tF (radialData A B d) (radialData R S d) := by
  have hA := le_congr (.eqRefl _) ha.eqSymm (Common.one_le_mul _ _ hR hF)
  refine equivalent_of_envelope _ _ _ _ (budget d B + budget d S)
    (radial_name A B d hA hd) (radial_name R S d hR hd) ?_
  unfold rawDiagonal
  ipra_enter with [hd,hR,hA,hF,ha,hb] using [subst_radialData,subst_budget]
  ipra_scope j sh Δ shifting [d,R,S,A,B,F]
  have he := (coefficient_range d' j hd).andE₁
  have same := sample_scale j R' S' A' B' F' (numerator d' j) (denominator j) hR hF he ha hb
  have left := against_radial_name j j A' B' d' j j hA hd (le_refl _) (le_refl _) (le_refl _)
  have right := against_radial_name j j R' S' d' j j hR hd (le_refl _) (le_refl _) (le_refl _)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive j)
    (distance_symmetric _ _ _ _ (unit_positive j)
      (distance_congr same (.eqRefl _) (.eqRefl _) (.eqRefl _) left)) right

#print axioms radial_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRadialScale
