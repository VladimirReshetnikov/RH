import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelTheta
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDirectHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalSplit

/-! The near-origin portion of the literal ordinary Mellin polynomial
inherits the finite Abel character bound through the exact reciprocal
seam, with one paid observation error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelHead

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TwistCharacterPowerBound (dyadicExponent)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaLeftMellinFineCells (powerPrecision thetaRadius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOrdinaryAbelTheta (odd_theta_abel_bound)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaPrimePrefixRadius (radius)
open TwistThetaReciprocalDirectHead (direct_head_prefix_bound)
open TwistThetaReciprocalOriginalPolynomial (sliceLogs original_slice_polynomial_distance)
open TwistThetaReciprocalOriginalRows (originalBody originalData)
open TwistThetaReciprocalOriginalSplit (zero_slice_evaluation)
open TwistThetaSquareRootMesh (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def headBudget (P : PTm n) : PTm n := num 320*(dyadicExponent P+two)

set_option maxHeartbeats 800000 in
theorem original_head_at_prime (prime A L V N p z Hpow w R B : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (clip : Γ ⊢[PRAAx] le L A) (hV : Γ ⊢[PRAAx] le one V) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] Primes.prime (succ prime)) (odd : Γ ⊢[PRAAx] par (succ prime) ≐ one)
    (late : Γ ⊢[PRAAx] le N (unit p)) (seam : Γ ⊢[PRAAx] num 16*(succ prime*A) ≐ V)
    (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two) :
    Γ ⊢[PRAAx] bounded (sum (originalBody plainBody) L (originalData N prime zero V one p zero z Hpow V w B))
      (headBudget (succ prime)) one := by
  let P := succ prime
  let C := num 8*(dyadicExponent P+two)
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ _
  have positive : Γ ⊢[PRAAx] le one (num 16*P) := by ipra_pos with [hP]
  have inside : Γ ⊢[PRAAx] le A V :=
    le_congr (one_mul A) ((by ipra_ring : Γ ⊢[PRAAx] (num 16*P)*A ≐ num 16*(P*A)).eqTrans seam)
      (mul_le_mul_right A positive)
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      bounded (thetaSum plainBody (Syn.shift N) (succ (Syn.shift prime)) (succ (var 0)) (Syn.shift V) one
        (Syn.shift p) zero (Syn.shift z)) (Syn.shift (C*scale P)) one) := by
    ipra_enter [hi] with [clip, inside, hV, hN, hp, odd, late]
      using [C, P, subst_thetaSum, TwistThetaSquareRootMesh.subst_scale, dyadicExponent,
        AnalyticNumberTheory.Fermat.subst_prime, subst_ap2, subst_unit]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    let q := succ (sh prime)
    have cap := odd_theta_abel_bound (sh N) q (succ i) (sh V) (sh p) (sh z)
      hN (Common.one_le_succ i) hV (le_trans (le_trans hi clip) inside) hp odd late
    have read : Δ ⊢[PRAAx] num 8*radius q ≐ (num 8*(dyadicExponent q+two))*scale q := by
      unfold radius scale
      ipra_ring
    exact bound_congr (.eqRefl _) read (.eqRefl _) cap
  have native := direct_head_prefix_bound plainBody P A L V C N prime one p zero z Hpow w R B hP hA hV clip seam phase
    (by simpa only [Syn.shift, PTm.subst_succ, PTm.subst_zero] using rows)
  exact bound_congr (.eqRefl _) (by unfold C headBudget; ipra_ring) (.eqRefl _) native

/-- The actual stored head has the Abel budget plus one adjustable
Taylor observation unit. -/
theorem stored_head_at_prime (prime A L V N p z Hpow w R B H M E r : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (clip : Γ ⊢[PRAAx] le L A) (hV : Γ ⊢[PRAAx] le one V) (hN : Γ ⊢[PRAAx] le one N)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le one H) (short : Γ ⊢[PRAAx] le L V)
    (hp : Γ ⊢[PRAAx] Primes.prime (succ prime)) (odd : Γ ⊢[PRAAx] par (succ prime) ≐ one)
    (pLate : Γ ⊢[PRAAx] le N (unit p)) (seam : Γ ⊢[PRAAx] num 16*(succ prime*A) ≐ V)
    (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one) (logs : Γ ⊢[PRAAx] sliceLogs zero L V E)
    (late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow)) (Taylor : Γ ⊢[PRAAx] le (num 5*thetaRadius V*H) (unit r)) :
    Γ ⊢[PRAAx] bounded (evaluate (originPolynomial plainBody L N prime V one p zero z M E r) (centered w B))
      (one+headBudget (succ prime)*H) H := by
  have native := original_head_at_prime prime A L V N p z Hpow w R B hA clip hV hN hp odd pLate seam phase
  have far := original_slice_polynomial_distance plainBody zero L N prime V one p zero z Hpow w B M E r
    hN hV hB (le_refl one) (plain_unit_amplitudes N zero) disk logs late short
  have close := distance_radius_mono _ _ _ _ _ _ (unit_positive r) hH
    (le_congr (.eqRefl _) (one_mul _).eqSymm Taylor) far
  have bound := GaussianReconstructionRoots.norm_from_distance _ _ one H (headBudget (succ prime)) one hH (le_refl one)
    (distance_symmetric _ _ one H hH close) native
  exact bound_congr (zero_slice_evaluation plainBody L N prime V one p zero z M E r (centered w B))
    (by ipra_ring) (Common.mul_one_right H) bound

#print axioms original_head_at_prime
#print axioms stored_head_at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelHead
