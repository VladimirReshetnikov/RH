import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Foundations.NaturalMinimum

/-! # The factorial value of a removed minimum

Scaling min(a,p V) by N!/p gives min((N!/p)a, N! V) for 1 ≤ p ≤ N.
When a = N W and W ≤ V this is at least N! W, with equality at V = W. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Primes

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.NaturalMinimum
  (minimum subst_minimum minimum_zero_left minimum_mono removed)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_le_right)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- c selects the input and l selects the part retained. -/
theorem factorial_removed (p N a V c l : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (cut : Γ ⊢[PRAAx] le p N)
    (hc : Γ ⊢[PRAAx] (c ≐ zero) ⋎ (c ≐ one)) (hl : Γ ⊢[PRAAx] (l ≐ zero) ⋎ (l ≐ one)) :
    Γ ⊢[PRAAx] quo (fact N) p*removed (c*a) (c*a*l) (p*V) ≐
      c*monus one l*minimum (quo (fact N) p*a) (fact N*V) := by
  have product : Γ ⊢[PRAAx] quo (fact N) p*(p*V) ≐ fact N*V := by
    ipra_lc 𝔞 V*natEq (factorial_quotient p N hp cut)
  unfold removed
  ipra_rcases hc as absent | present with [hl,product]
  · ipra_rw* [absent,zero_mul,minimum_zero_left,monus_self,mul_zero] using [subst_minimum]
  ipra_rcases hl as gone | kept with [present,product]
  · ipra_rw* [present,gone,one_mul,mul_zero,minimum_zero_left,monus_zero] using [subst_minimum]
    unfold minimum meet
    exact (Common.monus_scale _ _ _).eqSymm.eqTrans
      (congrMonus (.eqRefl _) ((Common.monus_scale _ _ _).eqSymm.eqTrans
        (congrMonus (.eqRefl _) product)))
  · ipra_rw* [present,kept,one_mul,Common.mul_one_right,monus_self,zero_mul,mul_zero]
      using [subst_minimum]

theorem factorial_minimum_lower {p N a V W : PTm k}
    (hp : Γ ⊢[PRAAx] le one p) (cut : Γ ⊢[PRAAx] le p N)
    (common : Γ ⊢[PRAAx] N*W ≐ a) (cap : Γ ⊢[PRAAx] le a (N*V)) :
    Γ ⊢[PRAAx] le (fact N*W) (minimum (quo (fact N) p*a) (fact N*V)) := by
  have left : Γ ⊢[PRAAx] le (fact N*W) (quo (fact N) p*a) := by
    ipra_le 𝔞 (quo (fact N) p*W)*sl cut with
      𝔞 W*natEq (factorial_quotient p N hp cut) - 𝔞 (quo (fact N) p)*natEq common
  have right := mul_le_mul_left (fact N)
    (Common.mul_cancel_le (le_trans hp cut) (le_congr common.eqSymm (.eqRefl _) cap))
  exact le_congr (meet_left right) (.eqRefl _) (minimum_mono left _)

theorem factorial_minimum_exact {p N a W : PTm k}
    (hp : Γ ⊢[PRAAx] le one p) (cut : Γ ⊢[PRAAx] le p N) (common : Γ ⊢[PRAAx] N*W ≐ a) :
    Γ ⊢[PRAAx] minimum (quo (fact N) p*a) (fact N*W) ≐ fact N*W :=
  le_antisymm (meet_le_right _ _) (factorial_minimum_lower hp cut common
    (le_congr common (.eqRefl _) (le_refl _)))

#print axioms factorial_removed
#print axioms factorial_minimum_lower
#print axioms factorial_minimum_exact

end LeanProofs.IPRA.AnalyticNumberTheory.Primes
