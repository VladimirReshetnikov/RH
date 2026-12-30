import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianRationalDyadicDecay
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellSum
import IPRADerivations.Analysis.Names.Arithmetic.GaussianWeightedSquare

/-! # A polynomial weight times a squared Gaussian

The clock for z is chosen from the weight cap, so it stays the same
when a sign or a phase of the weight changes. One copy of z absorbs
the entire required decay. The other copy is bounded by one. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellDecay

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalConjugation (point_bound)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product_one_right)
open GaussianShellBudget (rate rate_le)
open GaussianWeightedSquare (clock unitInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedF := GaussianWeightedSquare.nameF decayF
def weightedData (A w a b : PTm n) := GaussianWeightedSquare.data A w (data a b)
ipra_subst weightedData

theorem unit_samples (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] unitInputs decayF (data a b) := by
  ipra_enter with [hb]
  simpa only [Syn.shift,subst_data,decay] using
    decay_one (Syn.shift a) (Syn.shift b) (var 0) hb

theorem weighted_fast (A w a b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] bounded w A one) :
    Γ ⊢[PRAAx] pointCN weightedF (weightedData A w a b) :=
  GaussianWeightedSquare.regular decayF A w _ (decay_fast a b hb) (unit_samples a b hb) hw

theorem weighted_bound (p A w a b R : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] bounded w A one) (h : Γ ⊢[PRAAx] le (R*b) a) :
    Γ ⊢[PRAAx] bounded (ap2 weightedF p (weightedData A w a b)) A (unit R) := by
  have hd := unit_positive (Γ := Γ) R
  have hz := point_bound _ _ _ (le_refl one) (decay_one a b (clock p A) hb)
  have sq := bounded_product_one_left hd hz (decay_bound a b R (clock p A) hb h)
  exact bound_congr (GaussianWeightedSquare.sample_at decayF p A w (data a b)).eqSymm
    (by ipra_ring) (.eqRefl _) (bounded_product_one_right hd sq hw)

/-- Zero weights allow the enclosing box to include points off the shell. -/
theorem shell_bound (p A w a b N r c : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] bounded w A one) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le (c * (two * N + one)) r)
    (h : Γ ⊢[PRAAx] le (r*r*b) (c*a) ⋎ bounded w zero one) :
    Γ ⊢[PRAAx] bounded (ap2 weightedF p (weightedData A w a b)) A (unit (rate N r)) := by
  refine .orE h (weighted_bound _ _ _ _ _ _ hb.wk hw.wk
    (rate_le N r a b c hc.wk hr.wk Prf.hyp0)) ?_
  exact GaussianWeightedSquare.sample_bound _ _ _ _ _ _ _
    (decay_one a b (clock p A) hb.wk) (unit_positive _)
    (GaussianCoefficientNameBounds.bounded_radius_mono w zero one _ _ (le_refl _) (unit_positive _)
      (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)) Prf.hyp0)

#print axioms unit_samples
#print axioms weighted_fast
#print axioms weighted_bound
#print axioms shell_bound

end LeanProofs.IPRA.Analysis.GaussianShellDecay
