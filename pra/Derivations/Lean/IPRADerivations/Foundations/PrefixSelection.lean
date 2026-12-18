import IPRADerivations.Foundations.PrefixSum
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # Selecting a suffix at a given rank among the retained extensions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PrefixSum

open_ipra exports
open HighDigitSum (terms high_at)
open BoundedReflection (sgB inst2_sgB)
open FilteredEnumeration (rank sel sel_spec)
open FilteredEnumerationCode (subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t P V x r : PTm n}

def suffix (f : PTm 2) (t P V x r : PTm n) :=
  sel (colB (terms f)) r V (pairT t (pairT P x))

ipra_subst suffix [subst_sel]

theorem rank_extensions (f : PTm 2) (t P V x : PTm n) :
    Γ ⊢[PRAAx] rank (colB (terms f)) V (pairT t (pairT P x)) ≐ extensions (sgB f) t P V x := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi]
  refine Prf.eqTrans ?_ (high_at _ _ _ _ _).eqSymm
  rw [inst2_sgB,inst2_sgB]
  exact Common.congrSg (high_at _ _ _ _ _)

theorem suffix_spec (f : PTm 2) (hr : Γ ⊢[PRAAx] lt r (extensions (sgB f) t P V x)) :
    Γ ⊢[PRAAx] lt (suffix f t P V x r) V ⋏
      neg (inst2 f (t + suffix f t P V x r * P) x ≐ zero) := by
  have h := sel_spec _ (lt_congr (.eqRefl _) (rank_extensions _ _ _ _ _).eqSymm hr)
  exact .andI h.andE₁ (.impI (h.andE₂.andE₁.wk.impE ((high_at _ _ _ _ _).eqTrans .hyp0)))

#print axioms suffix_spec

end LeanProofs.IPRA.Foundations.PrefixSum
