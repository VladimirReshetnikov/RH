import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportCodes

/-! # A common payload on the two orientations

If the data are unchanged by −p, they are unchanged by p² as well.
This stronger assumption also identifies the nonzero code on either
side with the data at the current site. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ModularArithmetic (negativePower subst_negativePower negative_product negative_times_odd)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ReducedResidues

theorem square_of_negative {p D V : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (negativePower p D one) V) :
    Γ ⊢[PRAAx] invariantUnder D (p*p) V := by
  have sq : Γ ⊢[PRAAx] rem (negativePower p D one * negativePower p D one) D ≐ rem (p*p) D := by
    have t : Γ ⊢[PRAAx] negativePower p D one ≐ negativePower p D (succ (two*zero)) := by
      ipra_rw [mul_zero] using [subst_negativePower]
    exact (rem_of_eq (congrMul (.eqRefl _) t)).eqTrans
      ((negative_times_odd p D zero hD).eqTrans (rem_of_eq (Common.pw_one _)))
  unfold invariantUnder
  ipra_enter [hs] with [hD,fixed,sq] using [subst_entry,subst_invariantUnder,subst_negativePower,
    subst_unitAction,phi,rem,subst_ap2]
  ipra_scope s sh Δ shifting [p,D,V]
  have image := unit_action_label D' _ _ s hD (negative_product p' D' one hD (ReducedResidues.shift_coprime cop).wk) hs
  have twice := unit_action_compose hD hs image sq
  exact (entry_congr (.eqRefl V') twice.eqSymm).eqTrans
    ((invariant_at fixed image.andE₁).eqTrans (invariant_at fixed hs))

#print axioms square_of_negative

end ReducedResidues

namespace EvenPowerSupport

open ReducedResidues (invariantUnder invariant_at oppositeCodes opposite_codes_at unit_action_label)

theorem opposite_code_choice {p D V s : PTm n} (q e : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (negativePower p D one) V) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let M := supportTable p q e D (oriented p D V)
    let U := oppositeCodes p D M
    Γ ⊢[PRAAx] entry U s ≐ zero ⋎ entry U s ≐ entry V s := by
  intro M U
  have ht := (unit_action_label D _ _ s hD (negative_product p D one hD cop) hs).andE₁
  have first := opposite_codes_at p D M s hs
  have same := invariant_at fixed hs
  ipra_rcases supported_code_choice p q e D V _ ht as off | keep with [first,same]
  · exact .orI₁ (first.eqTrans off)
  · exact .orI₂ (first.eqTrans (keep.eqTrans same))

#print axioms opposite_code_choice

end EvenPowerSupport
end LeanProofs.IPRA.AnalyticNumberTheory
