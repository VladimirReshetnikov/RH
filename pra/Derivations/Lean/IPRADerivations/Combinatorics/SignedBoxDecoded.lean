import IPRADerivations.Combinatorics.SignedBoxAddresses

/-! # Recovering the nonzero array carried by a shell address

For an arbitrary supported word read its signed entries directly.
Repacking uses the same radius and recovers the original rank.
The support program need not be invariant under a change of offset. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Combinatorics.SignedBoxShell

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 3} {f : ZB}
variable {H r p t x : PTm n}

def decoded : ZB :=
  ⟨first (fstT (var 1)) (sndT (var 1)) (var 0),fstT (var 1)⟩

theorem decoded_at (r w i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ⟨first r w i,r⟩ (decoded.val i (pairT r w)) := by
  apply ZT.eq_symm
  apply ZT.eq_of_parts <;> dsimp [decoded,ZB.val] <;> ipra_eval! [subst_first]

theorem represents_decoded (H r w : PTm n) :
    Γ ⊢[PRAAx] represents decoded H (pairT r w) r w := by
  unfold represents
  ipra_enter [_hi] using [subst_pairT]
  exact decoded_at _ _ _

theorem canonical_radius (ht : Γ ⊢[PRAAx] lt t (size E H r p))
    (h : Γ ⊢[PRAAx] represents f H x r (word E H r p t)) :
    Γ ⊢[PRAAx] r ≐ shell f H x := by
  have e := witness_spec ht
  refine le_antisymm (boundary_le e.andE₁ e.andE₂ (common_entries h (encode_represents f H x))) ?_
  have u := ZB.radius_spec f (two*H) x (ZB.radius_nonempty f _ x (represented_nonzero ht h))
  have z := IntOrder.zabs_congr (ZT.toZ_eq (represents_at h u.andE₁))
  exact le_congr (z.eqTrans u.andE₂) (.eqRefl _) (first_le _ _ _)

theorem canonical_word (ht : Γ ⊢[PRAAx] lt t (size E H r p))
    (h : Γ ⊢[PRAAx] represents f H x r (word E H r p t)) :
    Γ ⊢[PRAAx] word E H r p t ≐ encode f H x :=
  word_eq_of_sameEntries (word_lt ht) (pack_lt f H _ x) (canonical_radius ht h)
    (common_entries h (encode_represents f H x))

theorem canonical_address (ht : Γ ⊢[PRAAx] lt t (size E H r p))
    (h : Γ ⊢[PRAAx] represents f H x r (word E H r p t)) :
    Γ ⊢[PRAAx] (r ≐ shell f H x) ⋏ (t ≐ position E f H p x) := by
  have eq := canonical_radius ht h
  refine .andI eq ((index_word ht).eqSymm.eqTrans ?_)
  unfold position
  ipra_rw [canonical_word ht h,eq] using [subst_index]

theorem decode_encode (ht : Γ ⊢[PRAAx] lt t (size E H r p)) :
    let z := pairT r (word E H r p t)
    Γ ⊢[PRAAx] (r ≐ shell decoded H z) ⋏ (t ≐ position E decoded H p z) :=
  canonical_address ht (represents_decoded _ _ _)

#print axioms decoded_at
#print axioms represents_decoded
#print axioms canonical_radius
#print axioms canonical_word
#print axioms canonical_address
#print axioms decode_encode

end LeanProofs.IPRA.Combinatorics.SignedBoxShell
