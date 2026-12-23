import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddUnitExchange
import IPRADerivations.Foundations.PermutationIncidenceBalance

/-! # Sums of codes transported by multiplication by −p

The map on reduced residues has a left inverse. The original table
can be arbitrary, without any assumption on its orbits. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry)
open LeanProofs.IPRA.Foundations.PermutationIncidence (pullback_sum)
open ModularArithmetic (negative_product subst_negativePower)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem opposite_sum (f : PTm 2) (x M : PTm n) {p D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (applyEntry f)) (phi D) (pairT (oppositeCodes p D M) x) ≐
      ap2 (sumF (applyEntry f)) (phi D) (pairT M x) := by
  refine pullback_sum f x (unit_action_map D _ _ hD (negative_product p D one hD cop)) ?_
  ipra_enter [hs] using [subst_oppositeCodes,subst_entry,subst_unitAction,subst_negativePower,phi,subst_ap2]
  exact (opposite_codes_at _ _ _ _ hs).eqSymm

#print axioms opposite_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
