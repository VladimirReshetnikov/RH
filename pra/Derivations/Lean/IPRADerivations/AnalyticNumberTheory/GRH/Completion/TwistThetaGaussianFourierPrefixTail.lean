import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierModeDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCesaro
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedCofinalModels

/-! The bilateral Gaussian Fourier prefixes have a uniform exact
finite suffix bound and a finite head norm bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianFourierPrefixTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianFourierModeDecay (fourier_norm fourier_inverse_square)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (positive_product)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open GaussianUniformFiniteSumBound (uniform_sum_bound)
open MetricTactics (bounded_sum_same)
open QSumTactics (qsum_distance_add_same qsum_split_of_eq)
open TwistThetaFejerCesaro (bilateral)
open TwistThetaPeriodizedCofinalModels (body data subst_data model_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem half_tail (f : PTm 2) (N L C D x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB f) N L C D (pairT N x)) :
    Γ ⊢[PRAAx] distanceBounded (sum f (N+L) x) (sum f N x) C (D*N) := by
  have tail := scaled_tail_bound_on (offB f) N L C D (pairT N x) hN hD rows
  have cut := qsum_split_of_eq f (Γ := Γ) (A := N) (B := L) (x := x) (.eqRefl (N+L))
  have read := (qsub_congr cut (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical (offB f) L (pairT N x)))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) tail

/-- Each additional pair of positive and negative Gaussian modes
costs its own reciprocal-square majorant. -/
theorem bilateral_tail (p e b c d z A N L J : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le b e)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (within : Γ ⊢[PRAAx] le (N+L) J)
    (hour : Γ ⊢[PRAAx] le (two*d*(J*J)) (unit p))
    (amplitude : Γ ⊢[PRAAx] bounded z A one) :
    let x := data p e b c d z
    Γ ⊢[PRAAx] distanceBounded (bilateral body (N+L) x) (bilateral body N x)
      (num 16*c*A) (d*N) := by
  intro x
  let f := shiftBody body
  let C := num 8*c*A
  have rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB f) N L C d (pairT N x) := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [hb, he, hc, hd, within, hour, amplitude] using [x, C, Syn.shift, subst_data, subst_pairT,
      unit, PTm.subst_mul, PTm.subst_add]
    let sh (w : PTm n) := Syn.shift w
    let i : PTm (n+1) := var 0
    let j := succ (sh N+i)
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    let x' := data (sh p) (sh e) (sh b) (sh c) (sh d) (sh z)
    have read := (inst2_offB_pair (Γ := Δ) f i (sh N) x').eqTrans
      (by simpa only [f, inst2_shiftBody] using model_at (Γ := Δ) (sh p) (sh e) (sh b) (sh c) (sh d) (sh z) j)
    have range : Δ ⊢[PRAAx] le j (sh J) := le_trans
      (le_congr (by unfold j; ipra_ring) (.eqRefl _) (add_le_add_left (sh N) hi)) within
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (fourier_inverse_square (sh p) (sh e) (sh b) j (sh J) (sh c) (sh d) (sh z) (sh A)
        hb he hc hd (Common.one_le_succ _) range hour amplitude)
  have h := half_tail f N L C d x hN hd rows
  have hD := positive_product (Γ := Γ) d N hd hN
  have fixed := distance_refl_zero (inst2 body zero x) (d*N) hD
  have pairs := qsum_distance_add_same hD h h
  have joined := qsum_distance_add_same hD fixed pairs
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold C; ipra_ring) (.eqRefl _) joined

theorem bilateral_bound (p e b c d z A N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (amplitude : Γ ⊢[PRAAx] bounded z A one) :
    Γ ⊢[PRAAx] bounded (bilateral body N (data p e b c d z)) ((A*two)*(one+two*N)) one := by
  let f := shiftBody body
  let x := data p e b c d z
  let B := A*two
  have prefixBound : Γ ⊢[PRAAx] bounded (sum f N x) (N*B) one := by
    apply uniform_sum_bound _ _ _ _ _ (le_refl one)
    ipra_enter [_live] with [hb, hc, amplitude] using [x, B, Syn.shift, subst_data]
    let sh (w : PTm n) := Syn.shift w
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have read : Δ ⊢[PRAAx] inst2 f i (data (sh p) (sh e) (sh b) (sh c) (sh d) (sh z)) ≐
        GaussianFourierGaussianRecurrence.gaussian (sh p) (sh e*succ i) (sh b) (sh c) (sh d) (sh z) := by
      simpa only [f, inst2_shiftBody] using model_at (Γ := Δ) (sh p) (sh e) (sh b) (sh c) (sh d) (sh z) (succ i)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (fourier_norm (sh p) (sh e) (sh b) (succ i) (sh c) (sh d) (sh z) (sh A) hb hc amplitude)
  have zeroBound := bound_congr (model_at p e b c d z zero).eqSymm (.eqRefl _) (.eqRefl _)
    (fourier_norm p e b zero c d z A hb hc amplitude)
  exact bound_congr (.eqRefl _) (by unfold B; ipra_ring) (.eqRefl _)
    (bounded_sum_same (le_refl one) zeroBound (bounded_sum_same (le_refl one) prefixBound prefixBound))

#print axioms half_tail
#print axioms bilateral_tail
#print axioms bilateral_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianFourierPrefixTail
