import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddCyclicIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFejerFunding

/-! A fixed head controls both the norm of the full odd periodization
and its variation near every cyclic shift. The seam and both tails
share a single dyadic unit of the error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerContinuity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction)
open GaussianFourierOddCyclicIncrement (cyclicError cyclic_increment cyclic_increment_complement)
open GaussianFourierOddPeriodization (firstWeight period)
open GaussianFourierOddPeriodizationIncrement (incrementError incrementUnits period_bound stepError)
open GaussianFourierOddPeriodizationTail (clockCost node_decay periodization_tail)
open GaussianRationalDistanceOrder (distance_from_model_comparison distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open RationalArgmin (rationalLE)
open TwistThetaFejerCyclicSupport (farWeightNumerator cyclic_kernel_far)
open TwistThetaFejerNativeFar (nativeKernel)
open TwistThetaGaussianPeriodizedFejer (phaseBudget)
open TwistThetaOddFejerFunding (headRadius localClock collarCharge)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem long_period_bound (q c d P r N L : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le r P)
    (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit q)) :
    Γ ⊢[PRAAx] bounded (period q c d P (N+L) r) (headRadius N d) one := by
  let D := (c*c)*N
  let A := num 4*(N*N)
  let T := num 48*(d*d)
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hc, hN] using [D]
  have small : Γ ⊢[PRAAx] bounded (period q c d P N r) A one := period_bound q c d P N r hP hd hr
  have scaled := bounded_radius_mono _ _ _ (A*D) D (le_refl _) hD (le_of_eq_add (d := zero) (by ipra_ring)) small
  have norm : Γ ⊢[PRAAx] bounded (period q c d P (N+L) r) (T+A*D) D :=
    norm_from_distance_same hD (periodization_tail q c d P r N L hP hc hd hN hr hour) scaled
  exact bounded_radius_mono _ _ _ _ _ hD (le_refl one)
    (by unfold headRadius A T; ipra_le 48*(𝔞 d)^2*sl hD) norm

private theorem step_paid (q t c d P N H r : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (near : Γ ⊢[PRAAx] le (r*H) P)
    (collar : Γ ⊢[PRAAx] le (collarCharge c d N*unit t) H)
    (clock : Γ ⊢[PRAAx] le (localClock t N) (unit q)) :
    Γ ⊢[PRAAx] le (two*incrementError q c d P N r*unit t) (two*incrementUnits q d P) := by
  have space := le_trans (mul_le_mul_left r collar) near
  unfold collarCharge at space
  unfold localClock at clock
  unfold incrementError incrementUnits stepError
  ipra_le 𝔞 (unit q)*sl space+𝔞 P*𝔞 (unit q)*sl hd+𝔞 d*𝔞 P*sl clock

private theorem endpoint_bound (q c d P N L : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit q)) :
    Γ ⊢[PRAAx] bounded (firstWeight q (N*P) P c d) (num 6*(d*d)) ((c*c)*N) := by
  have endpoint := node_decay q (N*P) P c d N (N+L) hP hc hd hN (le_refl _)
    (mul_le_mul_right _ (le_succ_self _)) (le_add_right _ _) hour
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos with [hc, hN]) (by ipra_pos with [hc, hN])
    (by ipra_le 6*(𝔞 d)^2*(𝔞 c)^2*𝔞 N*sl hN) endpoint

private theorem local_paid (q t c d P N L H a b r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a P) (hb : Γ ⊢[PRAAx] le b P)
    (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit q))
    (collar : Γ ⊢[PRAAx] le (collarCharge c d N*unit t) H)
    (clock : Γ ⊢[PRAAx] le (localClock t N) (unit q))
    (tail : Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) ((c*c)*N))
    (near : Γ ⊢[PRAAx] le (r*H) P) :
    let D := (c*c)*N
    let V := incrementUnits q d P
    (Γ ⊢[PRAAx] distanceBounded (period q c d P N b) (period q c d P N a)
      (cyclicError q c d P N r (num 6*(d*d)) D) (V*D)) →
    (Γ ⊢[PRAAx] distanceBounded (period q c d P (N+L) b) (period q c d P (N+L) a) (num 3) (unit t)) := by
  intro D V close
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hc, hN] using [D]
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hP (positive_product _ _ hd (unit_positive q))
  have hVD := positive_product _ _ hV hD
  have first := periodization_tail q c d P b N L hP hc hd hN hb hour
  have last := periodization_tail q c d P a N L hP hc hd hN ha hour
  have raw := distance_from_model_comparison _ _ _ _ _ hVD hD first close last
  have step := step_paid q t c d P N H r hd near collar clock
  refine distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hVD hD) (unit_positive t) ?_ raw
  change Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) D at tail
  change Γ ⊢[PRAAx] le (two*incrementError q c d P N r*unit t) (two*V) at step
  change Γ ⊢[PRAAx] le
    (((two*incrementError q c d P N r*D+two*(num 6*(d*d))*V)*D+(num 48*(d*d)+num 48*(d*d))*(V*D))*unit t)
    (num 3*((V*D)*D))
  ipra_le (𝔞 D)^2*sl step+𝔞 V*𝔞 D*sl tail

/-- At every shift either the entire periodization changes by at most
three dyadic units or the sampled kernel has its far-field bound. -/
theorem shifted_alternative (p q s t P M c d N L H a r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] lt a P) (hr : Γ ⊢[PRAAx] lt r P)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H)
    (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit q))
    (collar : Γ ⊢[PRAAx] le (collarCharge c d N*unit t) H)
    (clock : Γ ⊢[PRAAx] le (localClock t N) (unit q))
    (tail : Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) ((c*c)*N)) :
    Γ ⊢[PRAAx] distanceBounded (period q c d P (N+L) (rem (a+r) P)) (period q c d P (N+L) a)
      (num 3) (unit t) ⋎ rationalLE (nativeKernel p P M r) (fraction (farWeightNumerator H) M) := by
  let D := (c*c)*N
  let b := rem (a+r) P
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hc, hN] using [D]
  have hb : Γ ⊢[PRAAx] le b P := le_of_lt (div_mod_at (Common.pos_of_one_le hP)).andE₂
  have last := endpoint_bound q c d P N L hP hc hd hN hour
  ipra_rcases le_total (r*H) P as close | away with
    [hP, hM, hc, hd, hN, hH, ha, hr, budget, hour, collar, clock, tail, hD, hb, last]
  · exact .orI₁ (local_paid q t c d P N L H a b r hP hc hd hN (le_of_lt ha) hb hour collar clock tail close
      (cyclic_increment q c d P N a r _ D hP hd hD ha (le_of_lt hr) last))
  · ipra_rcases le_total ((monus P r)*H) P as rear | both with
      [hP, hM, hc, hd, hN, hH, ha, hr, budget, hour, collar, clock, tail, hD, hb, last, away]
    · exact .orI₁ (local_paid q t c d P N L H a b (monus P r) hP hc hd hN (le_of_lt ha) hb hour collar clock tail rear
        (cyclic_increment_complement q c d P N a r _ D hP hd hD ha (le_of_lt hr) last))
    · unfold phaseBudget at budget
      ipra_rcases budget as ⟨hp, reserve, chord, complement, multiply⟩
      exact .orI₂ (cyclic_kernel_far p s P M r H zero zero hP hM hH hr away both hp reserve chord complement multiply)

#print axioms long_period_bound
#print axioms shifted_alternative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerContinuity
