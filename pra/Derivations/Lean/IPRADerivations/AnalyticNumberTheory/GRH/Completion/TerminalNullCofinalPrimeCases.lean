import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullInertCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalStageCases

/-! # A single prime classification for the whole product of lifts

The three alternatives depend only on the prime, the source modulus,
the twist and the number of lifts. In the short case the same odd
exponent works at every lift, regardless of the filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNullFrame.PrimeStage (inert_rates)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier)

variable {Γ : List (Fm PTm 1)}

def activeData (s : Inputs) (u t B P p : PTm 1) :=
  source s.leftModulus s.twist ⋏ source s.rightModulus s.twist ⋏
  le (cutoffWithPrincipal s t) u ⋏ le one B ⋏
  dvd (num 18480) s.leftModulus ⋏ dvd s.leftModulus (two*(s.twist+one)) ⋏
  (rem s.twist (num 18480) ≐ num 9239) ⋏
  (smallNonsplit s.twist p (data s u t B P).far ≐ one)

def ordinaryRate (z : SourceData) (p : PTm 1) :=
  neg (p ≐ z.twist) ⋏
    ((liftMultiplier z.lifts p ≐ z.lifts) ⋎ OppositeOrder.test p z.modulus z.lifts)

def shortRate (z : SourceData) (p : PTm 1) :=
  let o := OppositeOrder.order p z.modulus
  let i := half o
  neg (p ≐ z.twist) ⋏ neg (dvd z.lifts (p+one)) ⋏ (o ≐ succ (two*i)) ⋏
    lt (pw p (two*i)) z.lifts ⋏ dvd z.modulus (pw p (succ (two*i))+one)

theorem fixed_prime_cases (s : Inputs) (u t B P p : PTm 1)
    (cfg : Γ ⊢[PRAAx] activeData s u t B P p) :
    let z := data s u t B P
    Γ ⊢[PRAAx] Primes.prime p ⋏ ((p ≐ z.twist) ⋎ ordinaryRate z p ⋎ shortRate z p) := by
  intro z
  unfold activeData at cfg
  ipra_rcases cfg as ⟨srcF,srcG,large,hB,orig,step,res,active⟩
  have first : Γ ⊢[PRAAx] lt zero z.lifts := pw_one_le Common.one_le_two _
  have rd := (cofinal_stage_cases s u t B P zero p zero srcF srcG large hB orig step res first active).andE₁
  have div := rd.andE₂.andE₂.andE₂.andE₂.andE₁
  ipra_rcases z.active_prime_guards rd orig step active as ⟨hp,away,_,sides⟩
  have cop := Gcd.coprime_divisors (gcd_prime hp away) (dvd_refl p) div
  have rates := inert_rates p z.modulus z.lifts srcF.andE₁ cop
  refine .andI hp ?_
  ipra_cases sides as [ram,inert] with [rates]
  · exact .orI₁ ram
  refine .orI₂ ?_
  ipra_cases rates as [full,other] with [inert]
  · exact .orI₁ (.andI inert.andE₁ (.orI₁ full))
  ipra_cases other.andE₂ as [gate,hit] with [inert]
  · exact .orI₁ (.andI inert.andE₁ (.orI₂ gate))
  exact .orI₂ (.andI inert.andE₁ hit)

#print axioms fixed_prime_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
