import IPRADerivations.Algebra.FiniteFields.Words.EvenExtension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalRowReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageInert
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRamifiedCollision

/-! # Residue degrees for the cofinal prime comparisons

The marked and ramified routes use the order of −p modulo the full
conductor. An auxiliary row makes the same choice whenever the lift
count misses p+1. The quadratic unit is only needed away from the twist. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open PrimeRemainderAdmissibleConductor (nearRank_dvd_conductor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNullFrame.PrimeStage (ramified_progression)
open TerminalOriginalPrimeExponent (SourceData)
open WordField (evenExtension opposite_even_extension padded_even_extension tested_even_extension)
open private leastExponent from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

variable {Γ : List (Fm PTm 1)}

def extensionDegree (z : SourceData) (p : PTm 1) : LiftRoute → PTm 1
  | ramified | marked => OppositeOrder.order p z.conductor
  | ordinary => WordField.paddedDegree p z.conductor two
  | auxiliary => WordField.testedDegree p z.conductor z.lifts

def rootGuards (z : SourceData) (p : PTm 1) : LiftRoute → Fm PTm 1
  | ramified => neg (dvd (pw two (num 4)) (p+one)) ⋏ dvd (pw two (num 4)) z.conductor
  | marked => noRoot p z.twist ⋏ neg (dvd z.lifts (p+one)) ⋏ dvd z.lifts z.conductor
  | ordinary | auxiliary => noRoot p z.twist

theorem auxiliary_marked_degree (z : SourceData) (p : PTm 1)
    (mode : Γ ⊢[PRAAx] marked.applies z p) :
    Γ ⊢[PRAAx] auxiliary.extensionDegree z p ≐ marked.extensionDegree z p :=
  WordField.tested_degree_of_miss z.conductor mode.andE₂.andE₁

theorem extension_guards (s : Inputs) (u t B P p : PTm 1) (route : LiftRoute)
    (cfg : Γ ⊢[PRAAx] activeData s u t B P p) :
    let z := data s u t B P
    (Γ ⊢[PRAAx] route.applies z p) →
    (Γ ⊢[PRAAx] Primes.prime p ⋏ rem p two ≐ one ⋏ par z.twist ≐ one ⋏
      le one z.conductor ⋏ neg (dvd p z.conductor) ⋏
      evenExtension p z.conductor (route.extensionDegree z p) ⋏ route.rootGuards z p) := by
  intro z mode
  unfold activeData at cfg
  ipra_rcases cfg as ⟨srcF,srcG,large,hB,orig,step,res,active⟩
  have first : Γ ⊢[PRAAx] lt zero z.lifts := pw_one_le Common.one_le_two _
  have rd := (cofinal_stage_cases s u t B P zero p zero srcF srcG large hB orig step res first active).andE₁
  ipra_rcases z.active_prime_guards rd orig step active as ⟨hp,nd,_,_⟩
  have inert := z.active_noRoot rd orig step active
  have hH := le_trans Common.one_le_two rd.andE₂.andE₂.andE₂.andE₁
  ipra_rcases ramified_progression res as ⟨div,h7⟩
  have h16 := dvd_trans_all (dvd_trans_all div orig) rd.andE₂.andE₂.andE₂.andE₂.andE₁
  have odd := HalfPeriodBit.odd_of_unit
    (dvd_trans_all (dvd_of_multiple (d := two) (x := num 16) (k := num 8) (by ipra_ring)) h16) (gcd_prime hp nd)
  have lifts := nearRank_dvd_conductor (Γ := Γ) s.leftModulus u
  refine .andI hp (.andI odd (.andI rd.andE₂.andE₁ (.andI hH (.andI nd ?_))))
  cases route with
  | ordinary => exact .andI (padded_even_extension hp hH nd) (inert mode.andE₁)
  | auxiliary =>
    exact .andI (tested_even_extension (j := leastExponent (num 4) u) hp hH nd lifts) (inert mode)
  | marked =>
    have miss := mode.andE₂.andE₁
    exact .andI (opposite_even_extension (j := leastExponent (num 4) u) hp hH nd miss lifts)
      (.andI (inert mode.andE₁) (.andI miss lifts))
  | ramified =>
    have four : Γ ⊢[PRAAx] pw two (num 4) ≐ num 16 := pw_numeral 2 4
    have wide := dvd_congr_left four.eqSymm h16
    have miss := OddPowerPeriod.no_hit_of_seven p (pw two (num 4)) one
      (dvd_congr four.eqSymm (dvd_refl _)) ((rem_of_eq mode).eqTrans h7)
    ipra_rw [pw_one p] at miss using [neg,dvd,rem,subst_ap2]
    exact .andI (opposite_even_extension hp hH nd miss wide) (.andI miss wide)

#print axioms auxiliary_marked_degree
#print axioms extension_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
