import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameImageIndex

/-! # Images of frames under a split injection

V has l rows and k columns. The generic results only need a left inverse
of V modulo p, since every product is reduced to its canonical word.
If V intertwines the actions, left multiplication sends frames to frames.
Two frames have the same image exactly when their products by V do. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m l k d j w U S B V M N X Y : PTm n}

theorem member_mul (hp : Γ ⊢[PRAAx] le two p) (sv : Γ ⊢[PRAAx] frameTest p l k V ≐ one)
    (stable : Γ ⊢[PRAAx] mul p l l k U V ≐ mul p l k k V S)
    (a : Γ ⊢[PRAAx] member p k d j S B M) :
    Γ ⊢[PRAAx] member p l d j U B (mul p l k (d*j) V M) := by
  have pos := le_trans Common.one_le_two hp
  have f := of_frameBody a.andE₂
  exact .andI (mul_lt _ _ _ _ _ pos) (frameBody_of (intertwines_comp pos stable f.andE₁)
    (frameTest_mul hp a.andE₁ sv f.andE₂))

/-- Any bounded factor of an ambient frame through V inherits both
the intertwining equation and a left inverse. -/
theorem member_of_mul (hp : Γ ⊢[PRAAx] le two p) (sv : Γ ⊢[PRAAx] frameTest p l k V ≐ one)
    (stable : Γ ⊢[PRAAx] mul p l l k U V ≐ mul p l k k V S)
    (hm : Γ ⊢[PRAAx] lt M (size p k (d*j))) (x : Γ ⊢[PRAAx] member p l d j U B X)
    (e : Γ ⊢[PRAAx] mul p l k (d*j) V M ≐ X) :
    Γ ⊢[PRAAx] member p k d j S B M := by
  have f := of_frameBody x.andE₂
  exact .andI hm (frameBody_of
    (factor_intertwines hp (frameInverse_spec sv).andE₂ stable f.andE₁ e)
    (frameTest_factor (le_trans Common.one_le_two hp) f.andE₂ e))

/-- The zero test for image inclusion is reflected as well as preserved.
Only the first of the two input matrices must be a frame. -/
theorem test_mul_iff (hp : Γ ⊢[PRAAx] le two p) (sv : Γ ⊢[PRAAx] frameTest p l k V ≐ one)
    (hm : Γ ⊢[PRAAx] lt M (size p k w)) (sm : Γ ⊢[PRAAx] frameTest p k w M ≐ one)
    (hn : Γ ⊢[PRAAx] lt N (size p k w)) :
    Γ ⊢[PRAAx] Fm.iff (test p l w (mul p l k w V M) (mul p l k w V N) ≐ zero)
      (test p k w M N ≐ zero) := by
  have pos := le_trans Common.one_le_two hp
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp,pos,sv,hm,sm,hn]
    have a := factor hp (mul_lt _ _ _ _ _ pos) h
    exact test_of_factor hp hm sm (frame_cancel hp (frameInverse_spec sv).andE₂
      (mul_lt _ _ _ _ _ pos) hn ((mul_assoc _ _ _ _ _ _ _ pos).eqSymm.eqTrans a))
  ipra_enter [h] with [hp,pos,sv,hm,sm,hn]
  exact test_of_factor hp (mul_lt _ _ _ _ _ pos) (frameTest_mul hp hm sv sm)
    ((mul_assoc _ _ _ _ _ _ _ pos).eqTrans (mul_eq _ _ _ _ (.eqRefl _) (factor hp hn h)))

theorem index_mul_iff (hp : Γ ⊢[PRAAx] le two p) (sv : Γ ⊢[PRAAx] frameTest p l k V ≐ one)
    (stable : Γ ⊢[PRAAx] mul p l l k U V ≐ mul p l k k V S)
    (a : Γ ⊢[PRAAx] member p k d j S B M) (b : Γ ⊢[PRAAx] member p k d j S B N) :
    Γ ⊢[PRAAx] Fm.iff
      (index p l d j U B (mul p l k (d*j) V M) ≐ index p l d j U B (mul p l k (d*j) V N))
      (index p k d j S B M ≐ index p k d j S B N) := by
  have outer := index_eq_iff hp (member_mul hp sv stable a) (member_mul hp sv stable b)
  have e := test_mul_iff hp sv a.andE₁ (of_frameBody a.andE₂).andE₂ b.andE₁
  have inner := index_eq_iff hp a b
  refine .andI ?_ ?_
  · ipra_enter [h] with [outer,e,inner]
    exact inner.andE₂.impE (e.andE₁.impE (outer.andE₁.impE h))
  ipra_enter [h] with [outer,e,inner]
  exact outer.andE₂.impE (e.andE₂.impE (inner.andE₁.impE h))

theorem kill_of_test (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt N (size p l w))
    (h : Γ ⊢[PRAAx] test p l w M N ≐ zero) (kill : Γ ⊢[PRAAx] mul p m l w Y M ≐ zero) :
    Γ ⊢[PRAAx] mul p m l w Y N ≐ zero := by
  have pos := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (.eqRefl _) (factor hp hn h).eqSymm).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ pos).eqSymm.eqTrans
      ((mul_eq _ _ _ _ kill (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ pos)))

theorem kill_of_index (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] member p l d j U B M) (b : Γ ⊢[PRAAx] member p l d j U B N)
    (e : Γ ⊢[PRAAx] index p l d j U B M ≐ index p l d j U B N)
    (kill : Γ ⊢[PRAAx] mul p m l (d*j) Y M ≐ zero) :
    Γ ⊢[PRAAx] mul p m l (d*j) Y N ≐ zero :=
  kill_of_test hp b.andE₁ ((index_eq_iff hp a b).andE₁.impE e) kill

#print axioms member_mul
#print axioms member_of_mul
#print axioms test_mul_iff
#print axioms index_mul_iff
#print axioms kill_of_test
#print axioms kill_of_index

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages
