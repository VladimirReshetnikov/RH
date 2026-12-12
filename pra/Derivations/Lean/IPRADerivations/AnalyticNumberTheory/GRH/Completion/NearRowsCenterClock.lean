import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCenterRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCentresClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedSourceConfiguration

/-! The original moving centre already pays for its own cutoff.
The fine dyadic denominator raised to the signed moment order is
large enough, without raising the external cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsCenterClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength)
open GaussianSignedObservationGrid (rounded)
open NodeCentresClock (centre_stage_paid)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderPairedSourceConfiguration
  (Inputs centerStage fineDenominator fine_clock_paid harmonicHorizon orderedGrid originalSource sourceStages)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open RHContourCenterRow (bits ready at_cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem dyadic (k a p K : PTm n)
    (hk : Γ ⊢[PRAAx] le k (pw a K)) (ha : Γ ⊢[PRAAx] le (num 16) a)
    (h : Γ ⊢[PRAAx] le a (unit p)) :
    Γ ⊢[PRAAx] le (unit (bits k+two)) (pw (unit p) (succ K)) := by
  have pay : Γ ⊢[PRAAx] le k (unit (p*K)) :=
    le_trans hk (le_congr (.eqRefl _) (pw_pow two p K) (pw_le_pw K h))
  have u := unit_monotone (binary_length_le_of_unit k _ pay)
  have v : Γ ⊢[PRAAx] unit (bits k+two) ≐ unit (binaryLength k)*num 16 := by
    have four : Γ ⊢[PRAAx] bits k+two ≐ binaryLength k+num 4 := by unfold bits; ipra_ring
    ipra_rw [four]
    exact (pw_add two (binaryLength k) (num 4)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 4))
  exact le_congr v.eqSymm (pw_succ _ _).eqSymm
    (Common.mul_le_mul (le_congr (.eqRefl _) (pw_pow two p K).eqSymm u) (le_trans ha h))

variable {Δ : List (Fm PTm 1)} (s : Inputs) (k : PTm 1)

private theorem horizon :
    Δ ⊢[PRAAx] le (pw (fineDenominator s) (succ (orderedGrid s).order)) (harmonicHorizon s) := by
  let d := sourceStages s s.leftModulus
  have localPay : Δ ⊢[PRAAx] le (pw (fineDenominator s) (succ (orderedGrid s).order))
      d.arithmeticHorizon :=
    le_trans (le_add_right _ _) (le_trans (le_add_left _ _) (le_add_left _ _))
  have common : Δ ⊢[PRAAx] le d.arithmeticHorizon (harmonicHorizon s) := by
    let c := PrimeRemainderSharedHarmonicHorizon.commonHorizon d (sourceStages s s.rightModulus)
    exact le_trans (le_add_right _ _) (le_congr (one_mul c) (.eqRefl _) (mul_le_mul_right c Common.one_le_two))
  exact le_trans localPay common

theorem clocks (ha : Δ ⊢[PRAAx] le (num 16) s.geometry.scale)
    (hk : Δ ⊢[PRAAx] le k (pw s.geometry.scale (orderedGrid s).order)) :
    Δ ⊢[PRAAx] le (centerClock (bits k+two) s.leftModulus s.length) (centerStage s s.leftModulus) ⋏
      le (unit (bits k+two)) (fact (harmonicHorizon s)) := by
  let a := s.geometry.scale
  let Q := fineDenominator s
  let K := (orderedGrid s).order
  have pos : Δ ⊢[PRAAx] le one a := le_trans (by ipra_pos) ha
  have cube : Δ ⊢[PRAAx] le (pw a (num 3)) Q :=
    le_trans (le_add_right _ _) (fine_clock_paid s pos).andE₂.andE₂.andE₂.andE₂
  have large : Δ ⊢[PRAAx] le (unit (bits k+two)) (pw Q (succ K)) :=
    dyadic k a _ K hk ha (le_trans (le_base_pw (by ipra_pos)) cube)
  exact .andI (centre_stage_paid _ _ _ a Q K (le_trans large
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (pw_one_le pos _)))))
    (le_trans large (le_trans (horizon s) (le_fact _)))

theorem component (t m κ L G : PTm 1)
    (h : Δ ⊢[PRAAx] ready s.leftModulus s.twist s.length t m κ L G)
    (hL : Δ ⊢[PRAAx] le k (unit L))
    (ha : Δ ⊢[PRAAx] le (num 16) s.geometry.scale)
    (hk : Δ ⊢[PRAAx] le k (pw s.geometry.scale (orderedGrid s).order)) :
    let f := originalSource s s.leftModulus
    let w := rounded κ G
    let F := fact (harmonicHorizon s)
    Δ ⊢[PRAAx] le (num 3*k*(F*w.neg+G*f.centerPos))
      (num 3*k*(G*f.centerNeg+F*w.pos)+F*G) := by
  ipra_rcases clocks s k ha hk as ⟨hs,hf⟩
  exact at_cutoff _ _ _ _ _ _ _ _ k _ _ h hL hs hf

#print axioms clocks
#print axioms component

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsCenterClock
