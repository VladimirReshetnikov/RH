import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCenterClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetPrice

/-! # The right center at the cofinal jet price

The physical fine mesh covers the sixth power of the near scale.
Its moment order therefore pays the precision needed for an error
of at most `1/x^6` in the signed center, including both roundings. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianSignedObservationGrid (rounded)
open NodeCentresClock (centre_stage_paid)
open PolynomialBisection (zle_scale_cancel)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterName (source nameF data observation_against_name)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent toleranceExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration
  (Inputs centerStage fineDenominator fine_clock_paid harmonicHorizon orderedGrid originalSource)
open Products (fact)
open RHContourCenterRow (bits)
open TerminalCenteredMesh (centreAt centre_at)
open TerminalGainPrice (at_variable)
open TerminalRateJetPrice (centerPos centerNeg)
open private dyadic horizon from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCenterClock

variable {Γ : List (Fm PTm 1)}

def precision (x : PTm 1) := bits (pw x (num 6))+two

/-- Both the stored rounding horizon and the right observation stage
are large enough at this precision. -/
theorem clocks (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let cfg := atNear s x t
    let r := precision x
    Γ ⊢[PRAAx] le (num 3*pw x (num 6)) (unit r) ⋏ le (unit r) (harmonicHorizon cfg) ⋏
      le (centerClock r s.rightModulus s.length) (centerStage cfg s.rightModulus) := by
  intro cfg r
  let a := cfg.geometry.scale
  let Q := fineDenominator cfg
  let K := (orderedGrid cfg).order
  let k := pw x (num 6)
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have guards := cofinal_guards s x t floor
  have h16 : Γ ⊢[PRAAx] le (num 16) a := le_trans (by ipra_le!)
    guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have ha : Γ ⊢[PRAAx] le one a := le_trans (by ipra_pos) h16
  have hk : Γ ⊢[PRAAx] le (succ (nearExponent t)) K := by
    change Γ ⊢[PRAAx] le (succ (nearExponent t)) (num 15+succ (succ (toleranceExponent t)))
    ipra_le! using [toleranceExponent]
  have size : Γ ⊢[PRAAx] le k (pw (pw a (num 6)) K) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (pw_le_pw (num 6)
      (le_trans (le_of_lt guards.andE₁.andE₂) (pw_le_pw_exp ha hk)))
  have wide : Γ ⊢[PRAAx] le (num 16) (pw a (num 6)) := le_trans h16 (le_base_pw (by ipra_pos))
  have step := (fine_clock_paid cfg ha).andE₂.andE₁
  let A := pw a (num 3)
  have cube : Γ ⊢[PRAAx] le (A*A) Q :=
    le_trans (show Γ ⊢[PRAAx] le (A*A) (num 3*A*A*(two*two)) by ipra_le!)
      (le_trans (le_add_right _ _) step)
  have fine : Γ ⊢[PRAAx] le (pw a (num 6)) Q :=
    le_congr (by dsimp only [A]; ipra_pow_eq) (.eqRefl _) cube
  have paid : Γ ⊢[PRAAx] le (unit r) (pw Q (succ K)) := dyadic k _ _ K size wide fine
  have four : Γ ⊢[PRAAx] unit (bits k) ≐ unit (binaryLength k)*num 4 :=
    (pw_add two (binaryLength k) two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))
  have third : Γ ⊢[PRAAx] le (num 3*k) (unit (bits k)) := by
    ipra_rw [four]
    ipra_le! with [(binary_length_correct (Γ := Γ) k).andE₁] using [unit]
  exact .andI (le_trans third (unit_monotone (le_add_right _ _))) (.andI
    (le_trans paid (horizon cfg)) (centre_stage_paid r s.rightModulus s.length a Q K (le_trans paid
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (pw_one_le ha _))))))

theorem horizon_lower (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (pw x (num 6)) (harmonicHorizon (atNear s x t)) := by
  have h := clocks s x t large
  exact le_trans (by ipra_le! with [h.andE₁]) h.andE₂.andE₁

/-- Exact transport of the two stored coordinates does not increase
the one-sided error when the price horizon is enlarged. -/
private theorem transport (H L k G P N : PTm 1) (w : ZT 1)
    (later : Γ ⊢[PRAAx] le H L)
    (h : Γ ⊢[PRAAx] le (k*(fact H*w.neg+G*P)) (k*(G*N+fact H*w.pos)+fact H*G)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (k*G)*(ZT.ofNat (centreAt H L P)-ZT.ofNat (centreAt H L N)))
      (ZT.ofNat (k*fact L)*w+ZT.ofNat (fact L*G)) := by
  cases w
  apply zle_scale_cancel (factorial_positive H)
  ipra_zle 𝔞 (fact L)*sl h with
    𝔞 (k*G)*natEq (centre_at H L P later) - 𝔞 (k*G)*natEq (centre_at H L N later)

def sample (s : Inputs) (j G : PTm 1) :=
  rounded (ap2 nameF j (data s.rightModulus s.twist s.length)) G

/-- Any later sample of the right center name, rounded at a sufficient
denominator `G`, bounds the actual signed center in both directions. -/
theorem at_sample (s : Inputs) (x t L j G : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (src : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (later : Γ ⊢[PRAAx] le (harmonicHorizon (atNear s x t)) L)
    (hj : Γ ⊢[PRAAx] le (precision x) j) (hg : Γ ⊢[PRAAx] le (unit (precision x)) G) :
    let k := pw x (num 6)
    Γ ⊢[PRAAx] zle (ZT.ofNat (k*G)*(ZT.ofNat (centerPos s x t L)-ZT.ofNat (centerNeg s x t L)))
      (ZT.ofNat (k*fact L)*sample s j G+ZT.ofNat (fact L*G)) ⋏
      zle (ZT.ofNat (k*fact L)*sample s j G)
        (ZT.ofNat (k*G)*(ZT.ofNat (centerPos s x t L)-ZT.ofNat (centerNeg s x t L))+ZT.ofNat (fact L*G)) := by
  intro k
  let cfg := atNear s x t
  let H := harmonicHorizon cfg
  let f := originalSource cfg cfg.rightModulus
  let r := precision x
  let z := ap2 nameF j (data s.rightModulus s.twist s.length)
  have pay := clocks s x t large
  have near := observation_against_name r j _ _ _ _ src hj pay.andE₂.andE₂
  have hd := unit_positive (Γ := Γ) r
  have close := RHContourCenterSlack.signed z z _ (fact H) G (unit r) k hd
    (le_trans pay.andE₂.andE₁ (le_fact H)) hg pay.andE₁
    (distance_symmetric _ _ _ _ hd near) (RationalArgmin.reflexive _)
  have other := RHContourCenterSlack.signed _ _ z G (fact H) (unit r) k hd hg
    (le_trans pay.andE₂.andE₁ (le_fact H)) pay.andE₁ near (RationalArgmin.reflexive _)
  simp only [centerPos,centerNeg,at_variable]
  refine .andI (transport H L k G f.centerPos f.centerNeg (sample s j G) later close) ?_
  have neg := transport H L k G f.centerNeg f.centerPos (-(sample s j G)) later
    (le_congr (congrMul (.eqRefl _) (add_comm _ _))
      (congrAdd (congrMul (.eqRefl _) (add_comm _ _)) (mul_comm _ _)) other)
  ipra_zle zsl neg

#print axioms clocks
#print axioms horizon_lower
#print axioms at_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetCenter
