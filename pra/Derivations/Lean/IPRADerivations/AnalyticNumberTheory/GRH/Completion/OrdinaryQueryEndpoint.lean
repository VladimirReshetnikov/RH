import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryWeightedInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalMargin
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicEndpointFloor
import IPRADerivations.Foundations.EndpointAbsorption

/-! # Paying the endpoint and selection errors at each prime

One copy of the local loss covers the upper harmonic endpoint on
the principal row and both rounding errors on the selected row.
The remaining principal sum can use the lower column throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.EndpointAbsorption (absorb)
open HarmonicLower (endpoint_floor lower_mesh_floor)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_scale_separation)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open TerminalDeterminantProduct (principal small_or_zero small_loss cofinal_principal cofinal_margin)
open TerminalGainCofinalSource (geometry placeCount_positive)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier)
open private boost from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport
open private small_bit chosen_guards from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable {Γ : List (Fm PTm 1)} (q : Request) (M B L p : PTm 1)

private theorem principal_off (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (off : Γ ⊢[PRAAx] smallNonsplit (sampleSource q M).twist p (sampleSource q M).far ≐ zero) :
    Γ ⊢[PRAAx] inst2 (principal (sampleSource q M)) p (var 0) ≐ zero := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have ok := (cofinal_margin s cutoffCoordinate t one (fieldPrime s t) src.andE₁ src.andE₂ high
    (le_refl _)).andE₁
  have support := small_or_zero (principalData q q.tailOrder one) p (var 0) ok hp
  simp only [at_variable] at support
  ipra_cases support as [active,inactive] with [off]
  · exact succ_ne_zero' _ (a := zero) (active.eqSymm.eqTrans off)
  exact inactive.andE₁

private theorem selected_endpoint (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hm : Γ ⊢[PRAAx] le one M)
    (far : Γ ⊢[PRAAx] le (sampleSource q M).far (sampleSource q M).exceptionPrime)
    (hb : Γ ⊢[PRAAx] le (cutoffCoordinate*(sampleSource q M).base) B)
    (hl : Γ ⊢[PRAAx] le (B*succ (sampleSource q M).exceptionPrime) L)
    (on : Γ ⊢[PRAAx] smallNonsplit (sampleSource q M).twist p (sampleSource q M).far ≐ one) :
    let z := sampleSource q M
    let l := logNum B (fact L) p
    Γ ⊢[PRAAx] le (orderScale q M*(z.rank*z.lifts*inst2 (principal z) p (var 0)*fact L+
      (two*samplePower q*z.lifts+num 3)*(B*l+fact L))) (B*z.rank*inst2 z.signed.neg p (var 0)*l) := by
  intro z l
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let a := z.placeCount*(x*z.base)
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  ipra_rcases geometry s x t one (fieldPrime s t) src.andE₁ src.andE₂ high (le_refl _)
    as ⟨hx,_,square,_,_,_,wide,_⟩
  ipra_rcases fixed_scale_separation s x t one src.andE₁ src.andE₂ high (le_refl _)
    as ⟨_,near,late,base,_⟩
  have xn : Γ ⊢[PRAAx] le x z.far := le_trans (le_base_pw (Common.one_le_succ (num 999999))) near
  have nb : Γ ⊢[PRAAx] le z.far z.base := le_trans (le_base_pw (Common.one_le_succ (num 999999))) late
  have xb : Γ ⊢[PRAAx] le x B := le_trans (le_congr (Common.mul_one_right x) (.eqRefl _)
    (mul_le_mul_left x (le_trans (Common.one_le_succ (num 4)) base))) hb
  have mx : Γ ⊢[PRAAx] le z.lifts x := Common.le_of_sq_le (le_trans square (mul_le_mul_right x hx))
  have ml : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have guards := chosen_guards _ _ _ on
  have hp := guards.andE₁.andE₁
  have pos := le_trans Common.one_le_two hp
  have pn := le_of_lt guards.andE₂
  have hf := placeCount_positive s x t one (fieldPrime s t) src.andE₁.andE₁
  have width : Γ ⊢[PRAAx] le (p*z.lifts) a :=
    le_trans (Common.mul_le_mul (le_trans pn nb) mx)
      (le_congr ((one_mul _).eqTrans (mul_comm x z.base)) (.eqRefl _) (mul_le_mul_right (x*z.base) hf))
  have window : Γ ⊢[PRAAx] le (num 4) (succ z.exceptionPrime) :=
    le_trans hx (le_trans xn (le_trans far (le_succ_self _)))
  have fit : Γ ⊢[PRAAx] le (num 4*B) (fact L) :=
    le_trans (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left B window))
      (le_trans hl (PsiModulus.le_fact _))
  have logs := endpoint_floor p B (fact L) hp (le_trans hx xb) fit
  have hq : Γ ⊢[PRAAx] le two q.movingInputs.leftModulus := by rw [query_modulus q]; ipra_le!
  have gain := cofinal_principal s x t one (fieldPrime s t) p hp hq
  have loss := small_loss z p (var 0) pos
  simp only [at_variable] at loss
  exact absorb p z.rank (fact z.far) (samplePower q) z.lifts B (fact L) l
    (inst2 (principal z) p (var 0)) (inst2 z.signed.neg p (var 0)) a z.baseLogDen z.baseLogNum
    (liftMultiplier z.lifts p) pos ml (sample_power_eq q (sample_rank_positive q M guard))
    (Common.one_le_succ _) (le_trans mx xb) width logs.andE₁ logs.andE₂
    (le_congr (.eqRefl _) (mul_assoc (num 4*fact z.far) z.placeCount (x*z.base)) gain)
    ((loss on).eqTrans (congrMul (congrMul (mul_assoc (num 4*fact z.far) z.placeCount
      (x*z.base)) (.eqRefl _)) (.eqRefl _)))
    (lower_mesh_floor z.base M hm wide) (boost _ _ ml)

theorem endpoint_at (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hm : Γ ⊢[PRAAx] le one M)
    (far : Γ ⊢[PRAAx] le (sampleSource q M).far (sampleSource q M).exceptionPrime)
    (hb : Γ ⊢[PRAAx] le (cutoffCoordinate*(sampleSource q M).base) B)
    (hl : Γ ⊢[PRAAx] le (B*succ (sampleSource q M).exceptionPrime) L)
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let z := sampleSource q M
    let l := logNum B (fact L) p
    Γ ⊢[PRAAx] le (orderScale q M*(z.rank*z.lifts*inst2 (principal z) p (var 0)*fact L+
      (two*samplePower q*z.lifts+num 3)*smallNonsplit z.twist p z.far*(B*l+fact L)))
      (B*z.rank*inst2 z.signed.neg p (var 0)*l) := by
  intro z l
  ipra_rcases small_bit z.twist p z.far as off | on with [guard,hm,far,hb,hl,hp]
  · have zeroRow := principal_off q M p guard hp off
    ipra_rw [zeroRow,off]
    ipra_le!
  ipra_rw [on,Common.mul_one_right]
  exact selected_endpoint q M B L p guard hm far hb hl on

#print axioms endpoint_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
