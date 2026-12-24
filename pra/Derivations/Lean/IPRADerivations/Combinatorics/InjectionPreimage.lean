import IPRADerivations.Combinatorics.FiniteRetraction
import IPRADerivations.Foundations.BoundedInverse

/-! # Traverse a finite interval in the order of a key

Given an injective key in the same interval, bounded search
recovers the original index from the key. The original program
decodes the search result, certifying a reindexing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.FiniteRetraction

open_ipra
open LeanProofs.IPRA.PairedSum (sndB inst2_sndB)
open LeanProofs.IPRA.Foundations.BoundedInverse

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm 2} {N z : PTm n}

def preimage (p : PTm 2) : PTm 2 :=
  boundedPreimage p (fstT (var 1)) (sndT (var 1)) (var 0)

theorem preimage_at (p : PTm 2) (N z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (preimage p) i (pairT N z) ≐ boundedPreimage p N z i := by
  ipra_eval [preimage,subst_boundedPreimage]

theorem reverse_at (p : PTm 2) (N z i : PTm n)
    (range : Γ ⊢[PRAAx] boundedRange p N z) (inj : Γ ⊢[PRAAx] boundedInjective p N z)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 (preimage p) i (pairT N z)) N ⋏
      (inst2 (sndB p) (inst2 (preimage p) i (pairT N z)) (pairT N z) ≐ i) := by
  have ok := bounded_preimage_spec p N z i range inj hi
  rw [inst2_sndB]
  exact .andI (lt_congr (preimage_at _ _ _ _).eqSymm (.eqRefl _) ok.andE₁)
    ((congrInst2 _ (preimage_at _ _ _ _) (snd_pair _ _)).eqTrans ok.andE₂)

theorem reverse_embeds (range : Γ ⊢[PRAAx] boundedRange p N z)
    (inj : Γ ⊢[PRAAx] boundedInjective p N z) :
    Γ ⊢[PRAAx] embeds (preimage p) (sndB p) N N (pairT N z) := by
  unfold embeds
  ipra_enter [hi] with [range,inj] using [boundedRange,subst_boundedInto,subst_boundedInjective]
  exact reverse_at _ _ _ _ range inj hi

#print axioms preimage_at
#print axioms reverse_at
#print axioms reverse_embeds

end LeanProofs.IPRA.Combinatorics.FiniteRetraction
