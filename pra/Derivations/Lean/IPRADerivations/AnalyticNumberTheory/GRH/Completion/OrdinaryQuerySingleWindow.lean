import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScalarModels
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # A single progression at two cutoffs

The paired integer window accepts weights `1` and `0`. Its error costs
one unit of the near rank. Use the rest of the scale allowance for
a difference of two smoothed prime sums with their logarithms.
Both observations use the original left source and its own mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear nearExponent cutoffFloor cofinal_guards)
open PrimeRemainderHarmonicBound (SmoothingData remainderDen remainderPos remainderNeg)
open PrimeRemainderNearPowerBound (positive_gap_power)
open PrimeRemainderNearScalePayment (window_error_le_one_rank)
open PrimeRemainderOneSidedTransfer (ordinary_cutoff_denominator_positive)
open PrimeRemainderPairScale (pair_scale_guards)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (originalSource)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field)
open RHEndpointUnit (cutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalContext (nearRow)
open TerminalGainPrice (at_variable)
variable {v : ℕ} {Δ : List (Fm PTm v)} {Γ : List (Fm PTm 1)}

/-- The signed difference of two remainders is bounded by `(K−1)/m`.
The extra product on the left reserves one rank unit for the window. -/
def windowDifference (a b : SmoothingData) (x y m K cn cp : PTm v) : Fm PTm v :=
  let D := remainderDen a x
  let F := remainderDen b y
  le (m*(F*remainderPos a x cn+D*remainderNeg b y cp)+D*F)
    (m*(F*remainderNeg a x cp+D*remainderPos b y cn)+D*F*K)

/-- Any shared center cancels on a common factorial horizon. -/
theorem windowDifference.center (a b : SmoothingData) (x y m K cn cp : PTm v)
    (horizon : Δ ⊢[PRAAx] scalarAt b.horizon y ≐ scalarAt a.horizon x)
    (h : Δ ⊢[PRAAx] windowDifference a b x y m K zero zero) :
    Δ ⊢[PRAAx] windowDifference a b x y m K cn cp := by
  let d (s : SmoothingData) (z : PTm v) :=
    phi (scalarAt s.modulus z)*scalarAt s.cutoff z*fact (scalarAt s.cutoff z)
  have fac := congrAp2 factF horizon (.eqRefl zero)
  unfold windowDifference at h ⊢
  ipra_le [remainderDen,remainderPos,remainderNeg,d] sl h with
    𝔞 m * 𝔞 (d a x) * 𝔞 (d b y) * (𝔞 cp - 𝔞 cn) * natEq fac

private theorem paid_window {A C D P Q F R S G B m K : PTm v}
    (hB : Δ ⊢[PRAAx] le one B) (hF : Δ ⊢[PRAAx] le one F) (hG : Δ ⊢[PRAAx] le one G)
    (pay : Δ ⊢[PRAAx] le (m*(num 3*one+two*zero)) (B*one))
    (window : Δ ⊢[PRAAx] le (B*(one*G*P+zero*F*S))
      (B*(one*G*Q+zero*F*R)+(num 3*one+two*zero)*F*G))
    (gap : Δ ⊢[PRAAx] le (m*(F*A+D*Q)+D*F) (m*(F*C+D*P)+D*F*K)) :
    Δ ⊢[PRAAx] le (m*A) (m*C+D*K) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hB hF) hG)
  ipra_le 𝔞 (B*G)*sl gap + 𝔞 (m*D)*sl window + 𝔞 (D*F*G)*sl pay

/-- At the left-only selected cutoff, compare just the prime and logarithm
terms. The center of neither source occurs as a summand. -/
def singleWindow (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1) : Fm PTm 1 :=
  let cfg := atNear s n t
  let N := selectedCutoff cfg one zero
  let f := originalSource cfg s.leftModulus
  windowDifference (nearSource cfg n) (atCutoff f.arithmetic) (var 0) (pairT N (var 0))
    (nearRank n) (pw cfg.geometry.scale (num 107)) zero zero

theorem single_window_power (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (h : Γ ⊢[PRAAx] singleWindow s n t) :
    let cfg := atNear s n t
    let f := originalSource cfg s.leftModulus
    let near := nearSource cfg n
    let x : PTm 1 := var 0
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro cfg f near x D E
  let a := cfg.geometry.scale
  let k := nearExponent t
  let m := nearRank n
  let N := selectedCutoff cfg one zero
  let g := originalSource cfg s.rightModulus
  have guards := cofinal_guards s n t large
  have scale := guards.andE₂.andE₁
  have h5 : Γ ⊢[PRAAx] le (num 5) a := le_trans (by ipra_le 𝔞 cfg.exponent + 3)
    (pair_scale_guards s.leftModulus s.rightModulus s.twist s.length cfg.exponent a scale).andE₁
  have ha : Γ ⊢[PRAAx] le one a := by ipra_le 4 + sl h5
  have ranks := admissible_rank_bounds n (le_trans (pw_one_le ha k) guards.andE₁.andE₁)
  have cap : Γ ⊢[PRAAx] le m (pw a (k+two)) := le_trans
    (le_trans (le_congr (Common.mul_one_right m) (.eqRefl _) (mul_le_mul_left m (pw_one_le Common.one_le_two _)))
      ranks.andE₂.andE₁)
    (le_congr (.eqRefl _)
      ((mul_comm a _).eqTrans ((pw_succ a (succ k)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))))
      (Common.mul_le_mul (le_trans (le_succ_self (num 4)) h5) (le_of_lt guards.andE₁.andE₂)))
  have pay := window_error_le_one_rank a cfg.exponent m (k+two) one zero h5 cap
    (zero_le _) (le_refl _)
  have win := paired_integer_window cfg one zero srcF srcG scale (le_refl _)
    (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _))
  have hN : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le Common.one_le_two _) win.andE₁.andE₁
  have hF := ordinary_cutoff_denominator_positive f.arithmetic N x hN
    (by simp only [x,at_variable]; exact srcF.andE₁)
  have hG := ordinary_cutoff_denominator_positive g.arithmetic N x hN
    (by simp only [x,at_variable]; exact srcG.andE₁)
  have gap := windowDifference.center near (atCutoff f.arithmetic) x (pairT N x) m
    (pw a (num 107)) (scalarAt f.centerNeg x) (scalarAt f.centerPos x)
    (at_cutoff_field f.arithmetic.horizon N x) h
  exact positive_gap_power n m (remainderPos near x (scalarAt f.centerNeg x))
    (remainderNeg near x (scalarAt f.centerPos x)) D (pw a (num 107)) a k (num 107) t
    ha guards.andE₁.andE₁ (le_congr (.eqRefl _) (Common.pw_two m).eqSymm ranks.andE₁)
    (le_refl _) (le_congr (by ipra_ring) (.eqRefl _) (le_add_left (num 214*t) (num 62501)))
    (paid_window (pw_one_le ha cfg.exponent) hF hG pay win.andE₂ gap)

def singlePrimeModels (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    r.cofinalGuard r.tailOrder ∈ theory M x →
    singleWindow r.movingInputs cutoffCoordinate (movingOrder r.tailOrder) ∈ theory M x

theorem rh_of_single_window_at_cutoff (h : singlePrimeModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  refine rh_of_eventual_at_cutoff (eventual_of_near_models cutoff ?_)
  intro r M x gen dom guard
  let t := r.tailOrder
  ipra_derive [row := h M x gen dom guard,down := guard]
  have src := r.cofinal_source t
  exact single_window_power r.movingInputs cutoffCoordinate (movingOrder t) src.andE₁.wk src.andE₂.wk
    (le_trans (le_add_right _ _) down.andE₂) row

#print axioms windowDifference.center
#print axioms single_window_power
#print axioms rh_of_single_window_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
