import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddUnitExchange
import IPRADerivations.Algebra.FiniteSeries.NegativePowerRoutes
import IPRADerivations.Algebra.FiniteSeries.GapProgression

/-! # One opposite table for the entire odd progression

Read a row from any exponent table at an odd exponent. The first row
of the progression 1, 3, 5, … then supplies the opposite entry at
every site, independently of how many pairs are being priced. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchanges subst_exchanges exchangeFamily)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps subst_positiveGaps positive_gap_at)
open ModularArithmetic (subst_negativePower)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem forward_odd_exchange {p D M : PTm n} (E r u i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (p*p) M)
    (hu : Γ ⊢[PRAAx] lt u r) (odd : Γ ⊢[PRAAx] entry E u ≐ succ (two*i)) :
    Γ ⊢[PRAAx] exchanges (entry (forwardTable p D E r) u) M (oppositeCodes p D M) (phi D) := by
  ipra_rw [forward_at p D E r u hu,odd] using [subst_exchanges,subst_unitAction,subst_negativePower]
  exact odd_exchange i hD cop fixed

theorem odd_gap_exchange {p D M : PTm n} (r : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (p*p) M) :
    Γ ⊢[PRAAx] exchangeFamily (forwardTable p D (positiveGaps two r) r)
      M (oppositeCodes p D M) (phi D) r := by
  unfold exchangeFamily
  ipra_enter [hu] with [hD,fixed] using [subst_entry,subst_exchanges,subst_forwardTable,
    subst_positiveGaps,subst_oppositeCodes,subst_invariantUnder,phi,subst_ap2]
  ipra_scope u sh Δ shifting [r]
  exact forward_odd_exchange _ _ _ u hD (ReducedResidues.shift_coprime cop).wk fixed hu (positive_gap_at two r' u hu)

theorem opposite_first (p D M r s : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (oppositeCodes p D M) s ≐
      entry M (entry (entry (forwardTable p D (positiveGaps two r) r) zero) s) := by
  have z : Γ ⊢[PRAAx] lt zero r := hr
  have first := (positive_gap_at two r zero z).eqTrans (congrSucc (mul_zero _))
  refine (opposite_codes_at p D M s hs).eqTrans (entry_congr (.eqRefl _) (entry_congr ?_ (.eqRefl _)))
  refine Prf.eqSymm ?_
  ipra_rw [forward_at _ _ _ _ _ z,first] using [subst_unitAction,subst_negativePower]

#print axioms forward_odd_exchange
#print axioms odd_gap_exchange
#print axioms opposite_first

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
