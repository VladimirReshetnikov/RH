import IPRADerivations.Analysis.Polynomials.Products.RationalIdentityLookup

/-! An identity dictionary on a longer list preserves every initial
address, even when later lookups reference the extended list. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAddressMap

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity identity_lookup subst_identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L T : PTm n}

theorem identity_preserves (ht : Γ ⊢[PRAAx] le (length L) (succ T)) :
    Γ ⊢[PRAAx] preservesRange L (redirect (pairT T zero) (identity (succ T))) := by
  unfold preservesRange
  ipra_enter [hj] with [ht] using [subst_length,subst_get,subst_redirect,subst_identity]
  have hit := le_trans hj ht
  have read := read_dictionary (W := pairT (Syn.shift T) zero)
    (identity (succ (Syn.shift T))) (lt_congr (.eqRefl _) (congrSucc (fst_pair _ _)).eqSymm hit)
  exact lt_congr (read.eqTrans (identity_lookup _ _ hit)).eqSymm (.eqRefl _) hj

#print axioms identity_preserves

end LeanProofs.IPRA.Analysis.RationalAddressMap
