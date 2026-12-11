import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripExponentialSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGrid
import IPRADerivations.Core.OrderTactics

/-! # A finite perturbation and mesh for the strip maximum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMaximumSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaStripNormalizationSchedule (stripHeight dampingDenominator damping_denominator_positive exponentRadius)
open TwistThetaStripExponentialSchedule (cutoff)
open TwistThetaStripGrid (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def positionalWeight (S k h : PTm n) : PTm n :=
  let R := stripHeight S k h+two
  R*R

def meshFloor (F V A : PTm n) : PTm n := succ (two*F*V*A)

def dampedDegree (N S k h j : PTm n) : PTm n := cutoff S k h j*two+N

theorem height_ge_five (S k h : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (num 5) (stripHeight S k h) := by
  have C := damping_denominator_positive (Γ := Γ) h
  have T : Γ ⊢[PRAAx] le one (pw (pw S k) (num 5)) := pw_one_le (pw_one_le hS k) _
  unfold stripHeight
  have first : Γ ⊢[PRAAx] le (num 5) (num 65536) := by ipra_le!
  exact le_trans first (le_congr (Common.mul_one_right _) (by ipra_ring)
    (mul_le_mul_left (num 65536) (Common.one_le_mul _ _ C T)))

theorem positional_weight_positive (S k h : PTm n) :
    Γ ⊢[PRAAx] le one (positionalWeight S k h) := by
  have hR : Γ ⊢[PRAAx] le one (stripHeight S k h+two) :=
    le_trans Common.one_le_two (le_add_left two (stripHeight S k h))
  exact Common.one_le_mul _ _ hR hR

/-- Every further refinement above the computed mesh floor satisfies the
strict fourth-order step inequality. -/
theorem mesh_step (F V U A B b : PTm n) (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B)
    (hb : Γ ⊢[PRAAx] le (meshFloor F V A) b) :
    Γ ⊢[PRAAx] lt (two*F*V*A) (one*U*B*(denominator b*denominator b)) := by
  have bPos : Γ ⊢[PRAAx] le one b := le_trans (Common.one_le_succ _) hb
  have den : Γ ⊢[PRAAx] le b (denominator b*denominator b) := by
    unfold denominator
    ipra_le! with [bPos]
  have hProd := Common.one_le_mul _ _ hU hB
  have prod : Γ ⊢[PRAAx] le b (one*U*B*(denominator b*denominator b)) :=
    le_trans den (le_congr (one_mul _) (by ipra_ring)
      (mul_le_mul_right (denominator b*denominator b) hProd))
  exact le_trans hb prod

theorem degree_at_least_three (N S k h j : PTm n) (hj : Γ ⊢[PRAAx] le (num 5) j) :
    Γ ⊢[PRAAx] le (num 3) (dampedDegree N S k h j) := by
  let R := exponentRadius S k h
  have read : Γ ⊢[PRAAx] cutoff S k h j ≐ GaussianRadiusExponentialName.index R zero+j :=
    (GaussianRadiusExponentialName.index_congr R (zero_add j).eqSymm).eqTrans
      (GaussianRadiusExponentialName.index_add R zero j)
  have hK : Γ ⊢[PRAAx] le j (cutoff S k h j) :=
    le_congr (.eqRefl _) read.eqSymm (le_add_left _ _)
  unfold dampedDegree
  ipra_le! with [hK, hj]

#print axioms mesh_step
#print axioms degree_at_least_three

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMaximumSchedule
