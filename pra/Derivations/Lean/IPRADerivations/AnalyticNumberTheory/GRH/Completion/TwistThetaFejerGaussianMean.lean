import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCesaroAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianFourierPrefixTail

/-! Uniform summability of the native Gaussian mode sequence removes
the Cesàro averaging, with explicit finite head and suffix costs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerGaussianMean

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul qadd_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRiemannRefinement (weight)
open MetricTactics (bounded_difference_same)
open TwistThetaFejerCesaro (prefixBody bilateral)
open TwistThetaFejerCesaroAverage (headDistances suffixDistances average_close)
open TwistThetaGaussianFourierPrefixTail (bilateral_bound bilateral_tail)
open TwistThetaPeriodizedCofinalModels (body data subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def headCost (A N : PTm n) : PTm n := num 4*A*(one+two*N)
ipra_subst headCost

private theorem head_distance (p e b c d z A N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (amplitude : Γ ⊢[PRAAx] bounded z A one) :
    Γ ⊢[PRAAx] headDistances body N (data p e b c d z) (headCost A N*(d*N)) (d*N) := by
  ipra_enter [hi] with [hb, hc, hd, hN, amplitude] using [headDistances, Syn.shift, subst_data, subst_headCost,
    PTm.subst_mul]
  let sh (w : PTm n) := Syn.shift w
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have a := bilateral_bound (sh p) (sh e) (sh b) (sh c) (sh d) (sh z) (sh A) i hb hc amplitude
  have bnd := bilateral_bound (sh p) (sh e) (sh b) (sh c) (sh d) (sh z) (sh A) (sh N) hb hc amplitude
  have earlier : Δ ⊢[PRAAx] le i (sh N) := le_of_lt hi
  have put : Δ ⊢[PRAAx] le ((sh A*two)*(one+two*i)) ((sh A*two)*(one+two*sh N)) := by
    ipra_le 4*𝔞 (sh A)*sl earlier
  have raw := bounded_difference_same (le_refl one) (bounded_radius_mono_one put a) bnd
  have D := positive_product (Γ := Δ) (sh d) (sh N) hd hN
  have scaled := distance_radius_scale (le_refl one) D raw
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [headCost, sh, Syn.shift]; ipra_ring) (one_mul _) scaled

private theorem suffix_distance (p e b c d z A N L : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le b e)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N)
    (hour : Γ ⊢[PRAAx] le (two*d*((N+L)*(N+L))) (unit p))
    (amplitude : Γ ⊢[PRAAx] bounded z A one) :
    Γ ⊢[PRAAx] suffixDistances body N L (data p e b c d z) (num 16*c*A) (d*N) := by
  ipra_enter [hi] with [hb, he, hc, hd, hN, hour, amplitude] using [suffixDistances, Syn.shift, subst_data,
    unit, PTm.subst_mul, PTm.subst_add]
  let sh (w : PTm n) := Syn.shift w
  let i : PTm (n+1) := var 0
  exact bilateral_tail (sh p) (sh e) (sh b) (sh c) (sh d) (sh z) (sh A) (sh N) i (sh N+sh L)
    hb he hc hd hN (add_le_add_left (sh N) (le_of_lt hi)) hour amplitude

/-- The exact Fejér average tends to an ordinary bilateral prefix.
The short prefix can be chosen before the number of averaged modes. -/
theorem gaussian_mean_close (p e b c d z A N L : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le b e)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N)
    (hour : Γ ⊢[PRAAx] le (two*d*((N+L)*(N+L))) (unit p))
    (amplitude : Γ ⊢[PRAAx] bounded z A one) :
    let M := N+L
    let x := data p e b c d z
    Γ ⊢[PRAAx] distanceBounded (qmul (weight one one M) (sum (prefixBody body) M x))
      (bilateral body N x) (N*(headCost A N*(d*N))+L*(num 16*c*A)) (M*(d*N)) := by
  intro M x
  have hM := le_trans hN (le_add_right N L)
  have D := positive_product (Γ := Γ) d N hd hN
  exact average_close body N L x (headCost A N*(d*N)) (num 16*c*A) (d*N)
    hM D (qadd_canonical _ _) (head_distance p e b c d z A N hb hc hd hN amplitude)
    (suffix_distance p e b c d z A N L hb he hc hd hN hour amplitude)

#print axioms gaussian_mean_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerGaussianMean
