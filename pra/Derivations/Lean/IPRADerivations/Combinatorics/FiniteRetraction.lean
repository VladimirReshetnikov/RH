import IPRADerivations.Foundations.FilteredInjection

/-! # Compare finite intervals using a computable left inverse

A map into a second interval needs a decoder only on its image.
Mutual embeddings suffice for equality of the two lengths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.FiniteRetraction

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank rank_bound boundedKeys distinctKeys distinctFrom)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G R S : PTm 2} {N M x y i : PTm n}

def embeds (F G : PTm 2) (N M x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    lt (inst2 F (var 0) (Syn.shift x)) (Syn.shift M) ⋏
    (inst2 G (inst2 F (var 0) (Syn.shift x)) (Syn.shift x) ≐ var 0))

ipra_subst embeds [Syn.subst_shift,Syn.shift_subst]

theorem embeds_at (h : Γ ⊢[PRAAx] embeds F G N M x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 F i x) M ⋏ (inst2 G (inst2 F i x) x ≐ i) := by
  ipra_elim h at i with [hi] using [embeds]

theorem size_le (h : Γ ⊢[PRAAx] embeds F G N M x) : Γ ⊢[PRAAx] le N M := by
  have all : Γ ⊢[PRAAx] rank one N x ≐ N := by
    refine Prf.eqTrans ?_ (sum_one_body N x)
    apply sum_congr_bounded
    ipra_enter [_hi]
    rw [inst2_sgB,show ∀ i z : PTm (n+1), inst2 (one : PTm 2) i z = one by simp [inst2]]
    exact Signum.sg_succ _
  refine le_congr all (.eqRefl _) (rank_bound (key := F) ?_ ?_)
  · unfold boundedKeys
    ipra_enter [hi,_ai] with [h] using [subst_embeds]
    exact (embeds_at h hi).andE₁
  · unfold distinctKeys distinctFrom
    ipra_enter [hi,_ai,hj,_aj,eq] with [h] using [subst_embeds]
    exact (embeds_at h hi).andE₂.eqSymm.eqTrans
      ((congrInst2 G eq (.eqRefl _)).eqTrans (embeds_at h hj).andE₂)

theorem size_eq (h : Γ ⊢[PRAAx] embeds F G N M x) (k : Γ ⊢[PRAAx] embeds R S M N y) :
    Γ ⊢[PRAAx] N ≐ M :=
  le_antisymm (size_le h) (size_le k)

#print axioms size_le
#print axioms size_eq

end LeanProofs.IPRA.Combinatorics.FiniteRetraction
