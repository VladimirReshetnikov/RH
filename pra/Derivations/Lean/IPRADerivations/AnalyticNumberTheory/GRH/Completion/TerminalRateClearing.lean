import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSchedule

/-! Clear the signed scalar comparison before choosing the later
harmonic mesh. The weight base divides the factorial denominator of
its own logarithm. This saves a factor of the base in the required
height denominator and matches the coefficient of the short volume. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClearing

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive factorial_quotient)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleMultiple (weight_base_window weightBaseHorizon)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open TerminalGainCofinalSource (data)
open TerminalGainScalarAmounts (commonFactor)

variable {Γ : List (Fm PTm 1)}

def coefficient (s : Inputs) (x t : PTm 1) :=
  let z := data s x t one zero
  fact (harmonicHorizon (atNear s x t))*(phi s.leftModulus*(z.far*fact x))

def common (s : Inputs) (x t : PTm 1) :=
  commonFactor (atNear s x t) (length (data s x t one zero).places) (totalPlaceCount x)

def denominator (s : Inputs) (x t B : PTm 1) :=
  let z := data s x t B zero
  coefficient s x t*fact z.far*common s x t*pw z.baseLogDen (num 3)*quo z.baseLogDen z.base

private theorem clear (b U K : PTm 1) (h : Γ ⊢[PRAAx] b*quo U b ≐ U) :
    Γ ⊢[PRAAx] K*pw U (num 3)*quo U b*b ≐ K*pw U (num 4) := by
  ipra_rw [pw_succ U (num 3)]
  exact (show Γ ⊢[PRAAx] K*pw U (num 3)*quo U b*b ≐ K*pw U (num 3)*(b*quo U b)
    by ipra_ring).eqTrans ((congrMul (.eqRefl _) h).eqTrans (by ipra_ring))

theorem exact_scale (s : Inputs) (x t B : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B zero
    Γ ⊢[PRAAx] le one (denominator s x t B) ⋏
      (denominator s x t B*z.base ≐ coefficient s x t*fact z.far*common s x t*pw z.baseLogDen (num 4)) := by
  intro z
  let N := z.far
  let H := fact (harmonicHorizon (atNear s x t))
  let b := z.base
  let U := z.baseLogDen
  have cut := (cofinal_cutoff_bounds s x t srcF srcG large).andE₂
  have hN : Γ ⊢[PRAAx] le one N := le_trans cut.andE₁ cut.andE₂.andE₁
  have win := (weight_base_window z.conductor N cut.andE₁ hN cut.andE₂.andE₁).andE₂
  have hb : Γ ⊢[PRAAx] le one b := le_trans (pw_one_le Common.one_le_two _) win.andE₁
  have bound : Γ ⊢[PRAAx] le b (weightBaseHorizon B N) :=
    le_trans (le_of_lt win.andE₂) (le_trans
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hB)) (le_succ_self _))
  have multiple : Γ ⊢[PRAAx] b*quo U b ≐ U := factorial_quotient b _ hb bound
  have hq := totient_positive s.leftModulus srcF.andE₁
  have hu : Γ ⊢[PRAAx] le one (length z.places) := (fixed_place_ratio s x t (le_trans (le_add_right _ _) large) (radix_room s x t large)).andE₁
  have hH : Γ ⊢[PRAAx] le one H := factorial_positive _
  have hU : Γ ⊢[PRAAx] le one U := factorial_positive _
  have hX := factorial_positive (Γ := Γ) x
  have hF := factorial_positive (Γ := Γ) N
  have hK : Γ ⊢[PRAAx] le one (coefficient s x t) := by
    change Γ ⊢[PRAAx] le one (H*(phi s.leftModulus*(N*fact x)))
    ipra_pos [hH,hq,hN,hX]
  have hC : Γ ⊢[PRAAx] le one (common s x t) := by
    change Γ ⊢[PRAAx] le one (length z.places*phi s.leftModulus*(N*fact N)*(H*H))
    ipra_pos [hu,hq,hN,hF,hH]
  have read := clear b U (coefficient s x t*fact N*common s x t) multiple
  have positive : Γ ⊢[PRAAx] le one (coefficient s x t*fact N*common s x t*pw U (num 4)) := by
    ipra_pos [hK,hF,hC,hU]
  exact .andI (OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) read.eqSymm positive)) read

#print axioms exact_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClearing
