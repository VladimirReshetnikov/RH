import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalAbsorb

/-! Both gain rows vanish off the support of the ordinary loss. Therefore
the numerical absorption criterion can be tested at arbitrary primes. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem small_or_zero (z : SourceData) (p y : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (smallNonsplit (scalarAt z.twist y) p (scalarAt z.far y) ≐ one) ⋎
      (inst2 (principal z) p y ≐ zero ⋏ inst2 (units z) p y ≐ zero) := by
  ipra_cases (lt_or_le p (scalarAt z.far y)) as [low,late] with [ok,hp]
  · ipra_cases (eq_or_ne (inst2 quadP p (scalarAt z.twist y)) zero) as [off,split] with [low,hp]
    · refine .orI₁ ?_
      unfold smallNonsplit
      ipra_rw [LeanProofs.IPRA.AnalyticNumberTheory.Valuation.isP_of_prime hp,
        Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ low),off,monus_zero]
      ipra_ring
    exact .orI₂ (zero_at_split z p y hp.andE₁ split)
  unfold valid at ok
  ipra_rcases ok as ⟨hQ,hx,hN,hb,div,_⟩
  exact .orI₂ (zero_after_far z p y hQ hx hN hb div late)

theorem pay_principal (z : SourceData) (p y c k : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (budget : Γ ⊢[PRAAx] le
      (k*scalarAt z.lifts y*c*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y))
      (scalarAt z.placeCount y*(scalarAt z.baseLogNum y*scalarAt z.baseLogNum y)*
        liftMultiplier (scalarAt z.lifts y) p)) :
    Γ ⊢[PRAAx] le
      (k*(scalarAt z.lifts y*inst2 (principal z) p y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y)))
      (inst2 z.signed.neg p y) := by
  ipra_cases (small_or_zero z p y ok hp) as [chosen,off] with [hp,hq,read,budget]
  · exact absorb_at z p y c k hp.andE₁ hq read chosen budget
  ipra_rw [off.andE₁]
  ipra_le!

theorem pay_special (z : SourceData) (p y c t : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (slots : Γ ⊢[PRAAx] le c (scalarAt z.placeCount y))
    (logs : Γ ⊢[PRAAx] le (t*scalarAt z.baseLogDen y) (scalarAt z.baseLogNum y))
    (special : Γ ⊢[PRAAx] (rem (pred p) (scalarAt z.lifts y) ≐ zero) ⋎
      (rem (succ p) (scalarAt z.lifts y) ≐ zero)) :
    Γ ⊢[PRAAx] le
      (t*t*(scalarAt z.lifts y*inst2 (principal z) p y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y)))
      (inst2 z.signed.neg p y) :=
  pay_principal z p y c _ ok hp hq read (special_budget _ _ _ _ _ _ _ special slots logs)

#print axioms small_or_zero
#print axioms pay_principal
#print axioms pay_special

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
