import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarClockBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount

/-! Pay the scalar change-of-mesh allowance using the original
cofinal place count, near rank and weight-base logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarCofinalBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient l0)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (marked_count_le_binary_order)
open PrimeRemainderAdmissibleConductor (selected_conductor)
open PrimeRemainderAdmissibleMultiple
  (baseExponent cutoffExponent weightBase weightBaseHorizon weight_base_window)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds fieldExponent placePeriodExponent)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces
  (cutoffWithPlaces field_fit fixed_place_ratio radix_room totalPlaceCount width)
open PrimeRemainderCofinalWeightBase (selected_weight_base)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalGainScalarAmounts (errorUnit)
open TerminalGainScalarMesh (errorBound)
open TerminalGainScalarMeshBudget (rate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem logarithm (M F q N : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le one N) (hqN : Γ ⊢[PRAAx] le q N)
    (hF : Γ ⊢[PRAAx] le (M*weightBase q N) F) :
    Γ ⊢[PRAAx] le F (logNum M F (weightBase q N)) := by
  let b := weightBase q N
  let k := baseExponent N
  have cutOne : Γ ⊢[PRAAx] le one (cutoffExponent N) := Common.one_le_succ _
  have four : Γ ⊢[PRAAx] le (num 4) k := by
    have h := pw_one_le cutOne (num 6)
    ipra_le! with [mul_le_mul_left (num 4) h] using [k,baseExponent]
  have bounds := weight_base_window q N hq hN hqN
  have low : Γ ⊢[PRAAx] le (pw two (num 4)) b :=
    le_trans (pw_le_pw_exp Common.one_le_two four) bounds.andE₂.andE₁
  have paid := le_trans (mul_le_mul_left M low) hF
  have log := (cutoff_log_dyadic_bounds M F b (num 4) (succ k) hM low (le_of_lt bounds.andE₂.andE₂)).andE₁
  exact Common.mul_cancel_le Common.one_le_two (by ipra_le! with [log,mul_le_mul_left two paid])

private theorem lifts (x m N : PTm n)
    (hx : Γ ⊢[PRAAx] le two x)
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hN : Γ ⊢[PRAAx] le (pw x (num 1000000)) N) :
    Γ ⊢[PRAAx] le m N := by
  have square : Γ ⊢[PRAAx] le (num 4) (x*x) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul hx hx)
  have cube : Γ ⊢[PRAAx] le (num 4*x) (pw x (num 3)) :=
    le_congr (.eqRefl _) ((pw_succ x two).eqTrans (congrMul (Common.pw_two x) (.eqRefl _))).eqSymm
      (mul_le_mul_right x square)
  have h₃ : Γ ⊢[PRAAx] le (num 3) (num 1000000) := by ipra_le!
  exact le_trans (le_congr (.eqRefl _) (Common.pw_two m) (le_base_pw Common.one_le_two))
    (le_trans hm (le_trans cube (le_trans (pw_le_pw_exp (le_trans Common.one_le_two hx) h₃) hN)))

variable {Δ : List (Fm PTm 1)}

theorem paid (s : Inputs) (x t B P L : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    let z := data s x t B P
    let config := atNear s x t
    let u := length z.places
    let c := totalPlaceCount x
    Δ ⊢[PRAAx] le (num 3*(z.lifts*pw z.baseLogDen (num 4))*errorBound config u c x L)
      (rate z.far*fact L*errorUnit config u c x z.baseLogNum) := by
  intro z config u c
  let a := config.geometry.scale
  let N := z.far
  let Q := z.conductor
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have room := radix_room s x t large
  have fit := field_fit s x t baseLarge
  have ratio := fixed_place_ratio s x t baseLarge room
  let e := fieldExponent x
  have size := marked_count_le_binary_order (width t) a s.leftModulus e fit.andE₂.andE₁ fit.andE₁
    fit.andE₂.andE₂.andE₁ fit.andE₂.andE₂.andE₂ room
  have factor : Δ ⊢[PRAAx] le one (coefficient (placePeriodExponent e)) := by ipra_pos using [coefficient,l0]
  have marked : Δ ⊢[PRAAx] le u c := le_trans size
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw two e) factor))
  have scales := selected_scale_separation s x t u c a B srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂ hB
  have high := scales.andE₂.andE₁
  have hx := scales.andE₁
  have hN : Δ ⊢[PRAAx] le x N := le_trans (le_base_pw (Common.one_le_succ (num 999999))) high
  have guards := cofinal_guards s x t baseLarge
  have ha₂ : Δ ⊢[PRAAx] le two a := le_trans (by ipra_le!) guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hx₂ := le_trans (le_trans ha₂ (le_base_pw (show Δ ⊢[PRAAx] le one (nearExponent t) by ipra_pos using [nearExponent])))
    guards.andE₁.andE₁
  have hm := lifts x z.lifts N hx₂ (admissible_rank_bounds x hx).andE₂.andE₁ high
  have conductor := selected_conductor s x t u c a srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂
  have logs := selected_weight_base s x t u c a B Q srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂ hB
    conductor.andE₁ conductor.andE₂
  have factorial : Δ ⊢[PRAAx] le (B*z.base) z.baseLogDen :=
    le_trans logs.andE₂.andE₂.andE₂.andE₁
      (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact (weightBaseHorizon B N))
  have lb := logarithm B z.baseLogDen Q N hB conductor.andE₁ (le_trans hx hN) conductor.andE₂ factorial
  exact TerminalGainScalarMeshBudget.cofinal config u c x z.baseLogDen L z.baseLogNum z.lifts right
    marked hN (totient_positive s.leftModulus srcF.andE₁) hm lb

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarCofinalBudget
