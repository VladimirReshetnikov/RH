import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.FactorialMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceCollision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedCredit

/-! # Credit for removing a class-one long row

The mark is the complement of the bit retained in liveMask. At the
first positive exponent the credit from every such row is at least
the multiplicity times N! times xb/N. This includes inert and ramified
rates and requires no restriction on the partner's class. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum subst_removed)
open PrimeRemainderPlaceWeights (offWeight weight_cap split_weight_bounds)
open ReducedResidues (label labels)
open TerminalLocalPrimeGain (multiplicity)
open TerminalOriginalPrimeGainSum (classOneMask subst_classOneMask)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

namespace TerminalNullChoice

def markedMask (q τ M : PTm k) := classOneMask q τ*monus one (eqb M zero)
ipra_subst markedMask [subst_classOneMask]

theorem mask_partition (q τ M : PTm k) :
    Γ ⊢[PRAAx] markedMask q τ M + liveMask q τ M ≐ classOneMask q τ := by
  ipra_lc [markedMask,liveMask] 𝔞 (classOneMask q τ)*natEq (Common.eqb_compl_add (Γ := Γ) M zero)

#print axioms subst_markedMask
#print axioms mask_partition

end TerminalNullChoice

namespace TerminalNullFrame

open TerminalNullChoice (markedMask)

theorem saving_at_one (d p q τ x N b M A W s t : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (cut : Γ ⊢[PRAAx] le p N)
    (src : Γ ⊢[PRAAx] entry A s ≐ classOneMask q τ*(x*b)) :
    Γ ⊢[PRAAx] credit d p one N (saving (pw p one) M A W s t) ≐
      multiplicity d p one*markedMask q τ (entry M s)*
        minimum (quo (fact N) p*(x*b)) (fact N*entry W t) := by
  have read := Primes.factorial_removed p N (x*b) (entry W t) (classOneMask q τ) (eqb (entry M s) zero)
    hp cut (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)
  unfold credit saving keptAt
  ipra_rw* [src,pw_one p] using [subst_removed,quo]
  ipra_lc [markedMask] 𝔞 (multiplicity d p one)*natEq read

/-- The first exponent pays for a marked source independently of the
target site. The cutoff p ≤ N is separate from N ≤ p^r. -/
theorem saving_bound (d p q D places x N b M s t : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (cut : Γ ⊢[PRAAx] le p N)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (ht : Γ ⊢[PRAAx] lt t (phi D)) :
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    Γ ⊢[PRAAx] le
      (multiplicity d p one*fact N*offWeight x N b*markedMask q (label D s) (entry M s))
      (credit d p one N (saving (pw p one) M A W s t)) := by
  intro A W
  have reads := actual_weights (Γ := Γ) D q places x N b
  have src : Γ ⊢[PRAAx] weightAt A W (labels D) q places x N b s := by
    ipra_elim reads at s with [hs] using [weightRows,subst_weightAt]
  have dst : Γ ⊢[PRAAx] weightAt A W (labels D) q places x N b t := by
    ipra_elim reads at t with [ht] using [weightRows,subst_weightAt]
  have cap := le_congr (.eqRefl _) (congrMul (.eqRefl N) dst.andE₂.eqSymm)
    (weight_cap (TerminalOriginalPrimeGain.selected places (label D t)) D x N b (x*b) hD hx hN hb div (le_refl _))
  have common := (split_weight_bounds D x N b hD hx hN hb div).andE₂.andE₂.andE₂.andE₂
  have lower := Primes.factorial_minimum_lower hp cut common cap
  have exactValue := saving_at_one d p q (label D s) x N b M A W s t hp cut src.andE₁
  exact le_congr (by ipra_ring) exactValue.eqSymm
    (mul_le_mul_left (multiplicity d p one*markedMask q (label D s) (entry M s)) lower)

#print axioms saving_at_one
#print axioms saving_bound

end TerminalNullFrame
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
