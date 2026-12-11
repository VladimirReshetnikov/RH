import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPointwisePoisson
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.EvalTactics

/-! On the compact time interval a different finite Fourier computation
at each time suffices for one common pair of weighted observations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPoissonInterval

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalReciprocalLattice (timeIndex subst_timeIndex)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryCompactPoisson (comparisonDenominator subst_comparisonDenominator)
open TwistThetaOrdinaryGaussClock (energyClock multiplier subst_energyClock subst_multiplier)
open TwistThetaOrdinaryObservationStability (cutoff clock subst_cutoff subst_clock)
open TwistThetaOrdinaryPointwisePoisson (reserve subst_reserve restore_at)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaPoissonGaussWeight (reflectedSample subst_reflectedSample)
open TwistThetaReciprocalOriginalMajorants (poissonAt poissonRows subst_poissonAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (negative : Bool) (P U V D z N S p q a b r s g : PTm n) : Fm PTm n :=
  let X := thetaSum plainBody (N+a) P U V one r zero z
  let Y := thetaSum plainBody (S+b) P V (P*U) one s zero z
  le p r ⋏ le q s ⋏ le (energyClock P D) g ⋏
    distanceBounded X (reflectedSample (multiplier negative P g) Y P U V) one D

ipra_subst sample [subst_thetaSum, subst_reflectedSample, subst_multiplier, subst_distanceBounded,
  subst_energyClock, one]

/-- At this time one may append coefficients and advance both Gaussian
clocks independently. The phase clock only has to meet its energy floor. -/
def atTime (negative : Bool) (P U V D z N S p q : PTm n) : Fm PTm n :=
  let sh (x : PTm n) := Syn.shift x
  let w : PTm (n+1) := var 0
  .ex (sample negative (sh P) (sh U) (sh V) (sh D) (sh z) (sh N) (sh S) (sh p) (sh q)
    (fstT (fstT w)) (sndT (fstT w)) (fstT (fstT (sndT w))) (sndT (fstT (sndT w))) (sndT (sndT w)))

ipra_subst atTime [subst_sample, Syn.subst_shift, Syn.shift_subst]

theorem at_time_of_sample (negative : Bool) (P U V D z N S p q a b r s g : PTm n)
    (h : Γ ⊢[PRAAx] sample negative P U V D z N S p q a b r s g) :
    Γ ⊢[PRAAx] atTime negative P U V D z N S p q := by
  refine .exI (pairT (pairT a b) (pairT (pairT r s) g)) ?_
  simp only [subst_sample, Syn.subst_inst_shift, subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero]
  ipra_transport h using [subst_sample] <;> ipra_pair_simp

def interval (negative : Bool) (P V D z N S p q : PTm n) : Fm PTm n :=
  let sh (x : PTm n) := Syn.shift x
  let U : PTm (n+1) := var 0
  .all (le one U ⟶ le U (sh V) ⟶ le (sh V) (num 16*(sh P*U)) ⟶
    atTime negative (sh P) U (sh V) (sh D) (sh z) (sh N) (sh S) (sh p) (sh q))

ipra_subst interval [subst_atTime, Syn.subst_shift, Syn.shift_subst, one]

/-- The reversed address stays in the compact interval even if the
unreversed last index I precedes its lower endpoint A. -/
theorem time_guards (P V A I i : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (short : Γ ⊢[PRAAx] le I V)
    (seam : Γ ⊢[PRAAx] num 16*(P*A) ≐ V) (hi : Γ ⊢[PRAAx] lt i (monus I A)) :
    let U := timeIndex A (monus I A) i
    Γ ⊢[PRAAx] le one U ⋏ le U V ⋏ le V (num 16*(P*U)) := by
  intro U
  have start : Γ ⊢[PRAAx] le A U := le_add_right _ _
  refine .andI (le_trans hA start) (.andI ?_
    (le_congr seam (.eqRefl _) (mul_le_mul_left _ (mul_le_mul_left P start))))
  ipra_cases le_total A I as [after, before] with [hi, short]
  · exact le_trans (add_le_add_left A (Common.monus_le_self (monus I A) i))
      (le_congr (eq_add_of_le after) (.eqRefl _) short)
  · exact lt_zero_absurd _ (lt_congr (.eqRefl _) before hi)

private theorem restore_time (negative : Bool) (d V T H z A L i N S p q : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) :
    let U := timeIndex A L i
    let P := succ d
    let M := num 16*P
    let E := reserve T H
    let D := comparisonDenominator P T (two*H)
    (Γ ⊢[PRAAx] le one U) → (Γ ⊢[PRAAx] le U V) → (Γ ⊢[PRAAx] le V (num 16*(P*U))) →
    (Γ ⊢[PRAAx] le (cutoff M E) N) → (Γ ⊢[PRAAx] le (cutoff P E) S) →
    (Γ ⊢[PRAAx] le (clock M E N) p) → (Γ ⊢[PRAAx] le (clock P E S) q) →
    (Γ ⊢[PRAAx] atTime negative P U V D z N S p q) →
    (Γ ⊢[PRAAx] poissonAt plainBody plainBody P V A L N S d one p q zero zero z T H i) := by
  intro U P M E D hU time back low high hp hq atU
  unfold atTime at atU
  ipra_obtain raw := atU with [prime, odd, hU, hV, hT, hH, time, back, low, high, hp, hq]
    using [U, P, M, E, D, par, AnalyticNumberTheory.Fermat.subst_prime, subst_poissonAt, subst_timeIndex,
      subst_cutoff, subst_clock, subst_reserve, subst_comparisonDenominator]
  ipra_scope w lift _
  unfold sample at raw
  ipra_rcases raw as ⟨hr, hs, hg, close⟩
  exact (restore_at negative (lift d) (timeIndex (lift A) (lift L) (lift i)) (lift V) (lift T) (lift H) (lift z)
    (lift N) (lift S) (lift p) (lift q) (fstT (fstT w)) (sndT (fstT w))
    (fstT (fstT (sndT w))) (sndT (fstT (sndT w))) (sndT (sndT w)) prime odd hU hV hT hH time back)
    low high hp hq hr hs hg close

set_option maxHeartbeats 350000 in
/-- Specialize the pointwise comparisons before opening their witnesses.
In particular there is no use of collection for an existential formula. -/
theorem poisson_rows (negative : Bool) (d V T H z A I N S p q : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hA : Γ ⊢[PRAAx] le one A) (short : Γ ⊢[PRAAx] le I V)
    (seam : Γ ⊢[PRAAx] num 16*(succ d*A) ≐ V) :
    let P := succ d
    let M := num 16*P
    let E := reserve T H
    let D := comparisonDenominator P T (two*H)
    (Γ ⊢[PRAAx] le (cutoff M E) N) → (Γ ⊢[PRAAx] le (cutoff P E) S) →
    (Γ ⊢[PRAAx] le (clock M E N) p) → (Γ ⊢[PRAAx] le (clock P E S) q) →
    (Γ ⊢[PRAAx] interval negative P V D z N S p q) →
    (Γ ⊢[PRAAx] poissonRows plainBody plainBody P V A (monus I A) N S d one p q zero zero z T H) := by
  intro P M E D low high hp hq allTimes
  unfold poissonRows
  ipra_enter [hi] with [prime, odd, hV, hT, hH, hA, short, seam, low, high, hp, hq, allTimes]
    using [M, P, E, D, par, AnalyticNumberTheory.Fermat.subst_prime, subst_cutoff, subst_clock,
      subst_reserve, subst_interval, subst_comparisonDenominator]
  ipra_scope i sh Δ shifting [d, V, T, H, z, A, I, N, S, p, q]
  let U := timeIndex A' (monus I' A') i
  ipra_rcases time_guards (succ d') V' A' I' i hA short seam hi as ⟨hU, time, back⟩
  unfold interval at allTimes
  ipra_specialize allTimes at U as atU with [hU, time, back] using [subst_atTime]
  exact (restore_time negative d' V' T' H' z' A' (monus I' A') i N' S' p' q' prime odd hV hT hH)
    hU time back low high hp hq atU

#print axioms at_time_of_sample
#print axioms poisson_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPoissonInterval
