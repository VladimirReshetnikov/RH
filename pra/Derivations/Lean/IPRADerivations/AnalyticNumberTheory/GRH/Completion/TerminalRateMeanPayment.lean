import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateGapPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassLedger

/-! # Paying for the positive errors of the marked-place comparison

The discrepancy of the log mean and the linear logarithm term together
use less than one hundredth of an original cubic unit. This comparison
uses only the mesh floor and the dyadic interval of the common base. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMeanPayment

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open FinalLevelPlaceCount (fullCount full_count_eq)
open PrimeRemainderAdmissibleMultiple (baseExponent weightBase weight_base_window)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

variable {Γ : List (Fm PTm 1)}

theorem linear (B q N M F : PTm 1) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (hqN : Γ ⊢[PRAAx] le q N) :
    let U := logDenominator B N
    let L := logNumerator B q N
    let G := logNum M F (weightBase q N)
    Γ ⊢[PRAAx] le (U*(F+num 32*G)) (num 100*F*L) := by
  intro U L G
  let b := weightBase q N
  let J := baseExponent N
  have logs := TerminalLogReserve.log_reserve B q N hB hq hN hqN
  have room : Γ ⊢[PRAAx] le (two*(B*pw two J)) U := by
    have read : Γ ⊢[PRAAx] two*(B*pw two J) ≐ B*pw two (succ J) := by ipra_pow_eq
    exact le_congr read.eqSymm (.eqRefl _) (le_trans (le_succ_self _) (le_fact _))
  have interval := weight_base_window q N hq (le_trans Common.one_le_two hN) hqN
  have high := le_of_lt interval.andE₂.andE₂
  have actual := DecayScheduleHarmonic.log_num_le_cutoff M F b (succ J) high
  have base : Γ ⊢[PRAAx] le (J*U) (two*L+two*(B*pw two J)) :=
    (cutoff_log_dyadic_bounds B U b J (succ J) hB interval.andE₂.andE₁ high).andE₁
  have bound : Γ ⊢[PRAAx] le (U+num 32*(succ J*U)) (num 100*L) := by
    have low : Γ ⊢[PRAAx] le (num 100*U) L := logs.andE₂
    ipra_le! with [base,room,low]
  have act : Γ ⊢[PRAAx] le G (succ J*F) := actual
  ipra_le! with [mul_le_mul_left (num 32*U) act,mul_le_mul_left F bound]

private theorem reserve (K f a G F U L ℓ : PTm 1)
    (hu : Γ ⊢[PRAAx] le one U) (hl : Γ ⊢[PRAAx] le (num 100*U) L)
    (log : Γ ⊢[PRAAx] le (U*(F+num 32*G)) (num 100*F*L))
    (scale : Γ ⊢[PRAAx] K*f*a*(L*L*L) ≐ ℓ*(U*U*U)) :
    Γ ⊢[PRAAx] le (num 100*(K*f*a*(F+num 32*G))) (F*ℓ) := by
  have paid := mul_le_mul_left (K*f*a) (Common.mul_le_mul (Common.mul_le_mul hl hl) log)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hu hu) hu)
  have cube := congrMul (Prf.eqRefl (Γ := Γ) (num 100*F)) scale
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 99))
  ipra_le! with [paid,cube]

/-- This price covers the mesh unit and the linear logarithm together.
It applies to either endpoint of the exceptional prime window. -/
theorem linear_price (s : Inputs) (x t B p M F : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let o := data s x t B p
    let K := denominator s x t B
    let f := fullCount s.leftModulus x
    let ℓ := TerminalAmountReserve.level s x t B
    let G := logNum M F o.base
    Γ ⊢[PRAAx] le (num 100*(K*f*(x*o.base)*(F+num 32*G))) (F*ℓ) := by
  intro o K f ℓ G
  have far := far_cutoff_guards s x t srcF srcG large
  have log := linear B o.conductor o.far M F hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have logs := TerminalLogReserve.log_reserve B o.conductor o.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have hL := le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 99)) logs.andE₁) logs.andE₂
  have eq := TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hB hL
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have read : Γ ⊢[PRAAx] f ≐ o.placeCount := full_count_eq _ _ srcF.andE₁ six
  exact reserve K f (x*o.base) G F o.baseLogDen o.baseLogNum ℓ logs.andE₁ logs.andE₂ log
    ((congrMul (congrMul (congrMul (.eqRefl K) read) (.eqRefl _)) (.eqRefl _)).eqTrans eq)

theorem cofinal (s : Inputs) (x t B p M F d : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (x*(data s x t B p).base) M)
    (mean : Γ ⊢[PRAAx] le d (fullCount s.leftModulus x*quo F M)) :
    let o := data s x t B p
    let K := denominator s x t B
    let f := fullCount s.leftModulus x
    let ℓ := TerminalAmountReserve.level s x t B
    let G := logNum M F o.base
    Γ ⊢[PRAAx] le (num 100*(K*(x*o.base)*(o.lifts*d+num 32*f*G))) (F*ℓ) := by
  intro o K f ℓ G
  have price := linear_price s x t B p M F left right srcF srcG large hB
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB as
    ⟨hx4,hr,hm,hk,_,_,hb,_⟩
  have lift := (size x o.lifts (auxiliaryRank x) o.rank hx4 hr hm hk).andE₁
  have base := le_trans (pw_one_le Common.one_le_two _) hb
  have xM := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left x base)) mesh
  have hM := le_trans (le_trans (Common.one_le_succ (num 3)) hx4) xM
  have small : Γ ⊢[PRAAx] le (o.lifts*d) (f*F) := by
    have quoBound : Γ ⊢[PRAAx] le (M*quo F M) F := Division.mul_quo_le (Common.pos_of_one_le hM)
    ipra_le! with [Common.mul_le_mul (le_trans lift xM) mean,mul_le_mul_left f quoBound] using [f]
  have high : Γ ⊢[PRAAx] le (o.lifts*d+num 32*f*G) (f*(F+num 32*G)) := by ipra_le! with [small]
  exact le_trans (le_congr (mul_assoc _ _ _) (by ipra_ring)
    (mul_le_mul_left (num 100*(K*(x*o.base))) high)) price

#print axioms linear_price
#print axioms linear
#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMeanPayment
