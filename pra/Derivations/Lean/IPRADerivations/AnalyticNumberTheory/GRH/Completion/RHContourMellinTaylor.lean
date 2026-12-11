import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExponentialRadiusIndependence
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz
import IPRADerivations.Analysis.Euler.Integration.Parameters.GaussianEulerPowerIncrement

/-! Compare an arbitrary late Taylor section at a stored logarithm
with the actual named power. The external degree need only pay for
the bounded input disk and the requested precision. An auxiliary
later power sample absorbs the evaluator's own cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinTaylor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (source coefficient powerExponentF powerExponentData powerRadius
  power_exponent_at powerClock powerF powerData power_regular)
open GaussianEulerPowerIncrement (point)
open GaussianExponentialReference (unit_monotone)
open GaussianNameEquivalence (point_at_later)
open GaussianPositiveRationalLogarithm (logF data sample name_regular)
open GaussianRadiusExponentialName (inputPrecision index sample_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same norm_from_distance_same)
open GaussianRationalExponentialTail (lastIndex last_successor scalar_cutoff_distance)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalUniformExponentialLipschitz (scalar_sum_lipschitz)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radius (M L : PTm n) := M*(L+num 10)
def order (M L m : PTm n) := lastIndex (radius M L) m
def logCost (M L m : PTm n) := pw (num 3) (radius M L)*(M*num 10)*unit m

ipra_subst radius
ipra_subst order
ipra_subst logCost

private theorem tail (z R d m : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one)
    (hd : Γ ⊢[PRAAx] le (lastIndex R m) d) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum z d) (scalarSum z (lastIndex R m)) one (unit m) := by
  have bound := scalar_cutoff_distance z R m (monus d (lastIndex R m)) hz
  have read : Γ ⊢[PRAAx] scalarSum z d ≐ scalarSum z (lastIndex R m+monus d (lastIndex R m)) :=
    sum_index_congr scalarBody (congrSucc (eq_add_of_le hd)) (.eqRefl _)
  exact GaussianRationalDistanceOrder.distance_radius_mono_den (unit_positive m)
    (unit_monotone (le_add_right m (num 3)))
    (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) bound)

private theorem log_error (a b L t k v : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b)
    (hk : Γ ⊢[PRAAx] le t k) (hv : Γ ⊢[PRAAx] bounded v L one)
    (log : Γ ⊢[PRAAx] distanceBounded v (sample t a b) (num 8) (unit t)) :
    Γ ⊢[PRAAx] bounded (sample k a b) (L+num 10) one ⋏
      distanceBounded (sample k a b) v (num 10) (unit t) := by
  have ht := unit_positive (Γ := Γ) t
  have close : Γ ⊢[PRAAx] distanceBounded (sample k a b) v (num 10) (unit t) := by
    ipra_metric_chain [point_at_later logF (data a b) t k (name_regular a b hs) hk,
      distance_symmetric _ _ _ _ ht log]
  have small := distance_radius_mono _ _ _ _ (num 10) one ht (le_refl _)
    (by ipra_le! with [ht]) close
  exact .andI (GaussianRationalReciprocal.bound_congr (.eqRefl _) (add_comm _ _) (.eqRefl _)
    (norm_from_distance_same (le_refl _) small hv)) close

private theorem index_le (R j : PTm n) : Γ ⊢[PRAAx] le j (index R j) := by
  have h := last_successor (Γ := Γ) R (j+num 4)
  ipra_le! with [h] using [index,GaussianRationalExponentialTail.cutoff,ExponentialTail.Nt]

/-- Logarithm and exponential clocks are independent. Neither clock
needs to be bounded above by the polynomial degree. -/
theorem power_distance (z B a b M L v d t p m : PTm n)
    (hs : Γ ⊢[PRAAx] source z B a b)
    (hc : Γ ⊢[PRAAx] bounded (coefficient z B) M one)
    (hv : Γ ⊢[PRAAx] bounded v L one)
    (log : Γ ⊢[PRAAx] distanceBounded v (sample t a b) (num 8) (unit t))
    (paid : Γ ⊢[PRAAx] le (logCost M L m) (unit t))
    (hd : Γ ⊢[PRAAx] le (order M L m) d) (hp : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum (qmul (coefficient z B) v) d)
      (point p z B a b) (num 5) (unit m) := by
  let j := p+t+order M L m
  let R := powerRadius z B a b
  let K := index R j
  let h := inputPrecision R j
  let k := powerClock h z B a b
  let c := coefficient z B
  let u := qmul c v
  let w := qmul c (sample k a b)
  have hM := unit_positive (Γ := Γ) m
  have ht := unit_positive (Γ := Γ) t
  have hk : Γ ⊢[PRAAx] le t k :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _))
      (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_add_right _ _))
  have hK : Γ ⊢[PRAAx] le (order M L m) K := le_trans (le_add_left _ _) (index_le R j)
  ipra_rcases log_error a b L t k v hs.andE₂ hk hv log as ⟨hlog,near⟩
  have hu : Γ ⊢[PRAAx] bounded u (radius M L) one := by
    unfold radius u c
    ipra_bound_arith with [hc,hv]
  have hw : Γ ⊢[PRAAx] bounded w (radius M L) one := by
    unfold radius w c
    ipra_bound_arith with [hc,hlog]
  have lipschitz := scalar_sum_lipschitz w u (radius M L) _ _ K ht hw hu
    (distance_mul_left_one ht hc near)
  have transfer := distance_radius_mono _ _ _ _ one (unit m) ht hM
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) lipschitz
  have read : Γ ⊢[PRAAx] point j z B a b ≐ scalarSum w K :=
    (sample_at powerExponentF R j (powerExponentData z B a b)).eqTrans
      (sum_index_congr scalarBody (.eqRefl _) (power_exponent_at h z B a b))
  have late := point_at_later powerF (powerData z B a b) p j (power_regular z B a b hs)
    (le_trans (le_add_right _ _) (le_add_right _ _))
  have power := GaussianRationalDistanceOrder.distance_radius_mono_den hM (unit_monotone hp)
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) late)
  ipra_metric_chain [tail u _ d m hu hd, distance_symmetric _ _ _ _ hM (tail u _ K m hu hK),
    distance_symmetric _ _ _ _ hM transfer,power]

#print axioms power_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinTaylor
