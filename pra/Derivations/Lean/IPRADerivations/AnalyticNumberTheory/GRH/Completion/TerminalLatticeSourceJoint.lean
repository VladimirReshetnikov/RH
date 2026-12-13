import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceEvaluation

/-! Control the mixed power sum under a change of the two labelled
lists. The bound allows either exponent to vanish and does not
require a positive lower bound for the charged entries. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr distance_radius_mono_den)
open GaussianRationalVariableHornerBudget (variation variation_prefix denominator denominator_positive)
open RationalGaussianEmbedding (embed)
open TerminalLatticeMixed (scalar bound multiply_error polynomial cap coordinates coordinate_at
  conjugateValue value_bound)
open TerminalGeneratorHankel (images)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalReciprocal (power)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (power_distance_bound bounded_power_integer)
open TerminalLatticeMixed (joint joint_at conjugateBody)

def rate (H Y i j : PTm n) :=
  pw Y j * GaussianRationalPowerDifference.budget H one i +
  pw H i * GaussianRationalPowerDifference.budget Y one j

ipra_subst rate [GaussianRationalPowerDifference.subst_budget]

theorem product_change (x y z w H Y i j D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] bounded x H one) (hz : Γ ⊢[PRAAx] bounded z H one)
    (hy : Γ ⊢[PRAAx] bounded y Y one) (hw : Γ ⊢[PRAAx] bounded w Y one)
    (e : Γ ⊢[PRAAx] distanceBounded x z one D) (f : Γ ⊢[PRAAx] distanceBounded y w one D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (power x i) (power y j)) (qmul (power z i) (power w j))
      (rate H Y i j) D := by
  have a := power_distance_bound _ _ _ _ _ i hd hx hz e
  have b := power_distance_bound _ _ _ _ _ j hd hy hw f
  have t := multiply_error _ _ _ _ _ _ hd (bounded_power_integer _ _ j hy) a
  exact distance_triangle_same _ _ _ _ _ _ hd
    (distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _) t)
    (multiply_error _ _ _ _ _ _ hd (bounded_power_integer _ _ i hz) b)

theorem joint_change (B V C W m H Y i j D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] images B m H) (hc : Γ ⊢[PRAAx] images C m H)
    (hv : Γ ⊢[PRAAx] images V m Y) (hw : Γ ⊢[PRAAx] images W m Y)
    (e : Γ ⊢[PRAAx] TerminalLatticeChart.labels B C m D)
    (f : Γ ⊢[PRAAx] TerminalLatticeChart.labels V W m D) :
    Γ ⊢[PRAAx] distanceBounded (joint B V m i j) (joint C W m i j) (m*rate H Y i j) D := by
  unfold joint
  ipra_qsum_dist (rate H Y i j) D [hl] with [hd,hb,hc,hv,hw,e,f]
  ipra_scope l sh Δ shifting [i,j]
  ipra_specialize hb at l as x with [hl] using [images]
  ipra_specialize hc at l as z with [hl] using [images]
  ipra_specialize hv at l as y with [hl] using [images]
  ipra_specialize hw at l as w with [hl] using [images]
  ipra_specialize e at l as t with [hl] using [TerminalLatticeChart.labels]
  ipra_specialize f at l as u with [hl] using [TerminalLatticeChart.labels]
  exact distance_congr (joint_at _ _ _ _ _).eqSymm (joint_at _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (product_change _ _ _ _ _ _ i' j' _ hd x z y w t u)

#print axioms joint_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
