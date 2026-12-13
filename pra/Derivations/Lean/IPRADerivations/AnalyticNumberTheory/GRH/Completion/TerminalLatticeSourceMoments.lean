import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceConjugates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceJoint

/-! A computed demand for the mixed power sum on labelled roots.
The growth factor depends on the two exponents, the polynomial,
the field and the charge. It is fixed before observing the roots. -/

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

def jointAt (F c G m i j r : PTm n) :=
  joint (observed F m r) (values F c G m r) m i j
def jointRate (F c G m i j : PTm n) :=
  m * rate (radius F m) (cap c G m (radius F m)) i j
def jointDemand (F c G m i j d : PTm n) :=
  let D := succ (jointRate F c G m i j) * d
  D + fine F c G m D

ipra_subst jointAt
ipra_subst jointRate
ipra_subst jointDemand

theorem mixed_close (F c G m i j d r s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le (jointDemand F c G m i j d) r)
    (hs : Γ ⊢[PRAAx] le (jointDemand F c G m i j d) s) :
    Γ ⊢[PRAAx] distanceBounded (jointAt F c G m i j r) (jointAt F c G m i j s) one d := by
  have h := Common.one_le_mul _ _ (Common.one_le_succ (jointRate F c G m i j)) hd
  have e := observed_labels F m _ r s hm rank h
    (le_trans (le_add_right _ _) hr) (le_trans (le_add_right _ _) hs)
  have f := values_close F c G m _ r s hm rank h
    (le_trans (le_add_left _ _) hr) (le_trans (le_add_left _ _) hs)
  have t := joint_change _ _ _ _ _ _ _ i j _ h (observed_data F m r hm rank).andE₂.andE₁
    (observed_data F m s hm rank).andE₂.andE₁ (size_at _ _ _ _ _ hm rank) (size_at _ _ _ _ _ hm rank) e f
  exact distance_radius_mono _ _ _ _ _ _ h hd (by unfold jointRate; ipra_le sl (zero_le d)) t

#print axioms mixed_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
