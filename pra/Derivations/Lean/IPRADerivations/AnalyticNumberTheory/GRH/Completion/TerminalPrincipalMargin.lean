import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalCofinal

/-! The cofinal logarithm reserve is squared in the local loss. It pays ten
thousand copies of the lifted principal term at either special residue. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at small_zero_at_cutoff)
open TerminalStandardTail (valid)
open Primes (prime)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (totalPlaceCount cutoffWithPlaces)
open TerminalGainCofinalSource (data)
open TerminalGainCofinalPlaces (fibre_read)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (fixed_place_ratio radix_room)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalLogReserve (log_reserve)

variable {Γ : List (Fm PTm 1)}

theorem cofinal_margin (s : Inputs) (x t B P : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B P
    Γ ⊢[PRAAx] valid z (var 0) ⋏ le (num 100*z.baseLogDen) z.baseLogNum := by
  intro z
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  let a := (atNear s x t).geometry.scale
  ipra_rcases selected_scale_separation s x t _ _ a B srcF srcG baseLarge ratio.andE₁
    (le_refl a) ratio.andE₂ hB as ⟨hx,hnear,_,hb,div,_⟩
  ipra_rcases far_cutoff_guards s x t srcF srcG large as ⟨far,hq,supported⟩
  have logs := log_reserve B z.conductor z.far hB hq far supported
  have hN := le_trans (le_base_pw (Common.one_le_succ (num 999999))) hnear
  have pos := le_trans (Common.one_le_succ (num 4)) hb
  simp only [valid,at_variable]
  exact .andI (.andI hq (.andI hx (.andI hN (.andI pos (.andI div logs.andE₁))))) logs.andE₂

theorem cofinal_special (s : Inputs) (x t B P p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le two s.leftModulus) (hp : Γ ⊢[PRAAx] prime p)
    (special : Γ ⊢[PRAAx] (rem (pred p) (data s x t B P).lifts ≐ zero) ⋎
      (rem (succ p) (data s x t B P).lifts ≐ zero)) :
    let z := data s x t B P
    Γ ⊢[PRAAx] le (num 100*num 100*(z.lifts*inst2 (principal z) p (var 0)*
      (z.baseLogDen*z.baseLogDen))) (inst2 z.signed.neg p (var 0)) := by
  intro z
  have pr := cofinal_margin s x t B P srcF srcG large hB
  have h := pay_special z p (var 0) (totalPlaceCount x) (num 100) pr.andE₁ hp
  simp only [at_variable] at h
  exact h hq (fibre_read s.leftModulus x) (slots_le_places s x t B P srcF.andE₁) pr.andE₂ special

#print axioms cofinal_margin
#print axioms cofinal_special

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
