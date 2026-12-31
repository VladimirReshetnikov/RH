import IPRADerivations.Foundations.QuotientCoordinates
import IPRADerivations.Foundations.SignedTupleSum

/-! # Reading a family of signed rows as one vector

The parameter program w selects the data for row j. Within a row
the original program f uses the offset i. Every valid index has a
row and an offset, even without a separate positivity assumption. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.QuotientCoordinates (bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowMajor (f : ZB) (w : PTm 2) : ZB :=
  bundle (k := 1) (f.val (rem (var 0) (var 1)) (inst2 w (quo (var 0) (var 1)) (var 2)))

theorem rowMajor_read (f : ZB) (w : PTm 2) (N x t : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((rowMajor f w).val t (pairT N x))
      (f.val (rem t N) (inst2 w (quo t N) x)) := by
  have h := bundle_at (Γ := Γ) (k := 1)
    (f.val (rem (var 0) (var 1)) (inst2 w (quo (var 0) (var 1)) (var 2))) t ![N,x]
  simp only [subst_val,subst_inst2,quo,rem,subst_ap2] at h
  exact h

theorem rowMajor_at (f : ZB) (w : PTm 2) (N x j i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq ((rowMajor f w).val (j*N+i) (pairT N x)) (f.val i (inst2 w j x)) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have h := div_mod_unique_at pos (congrAdd (mul_comm j N) (.eqRefl i)) hi
  exact ZT.derive ((ZT.toZ_eq (rowMajor_read f w N x _)).trans
    (toZ_val_congr f h.andE₂ (congrInst2 w h.andE₁ (.eqRefl x))))

theorem rowMajor_index (L N t : PTm n) (ht : Γ ⊢[PRAAx] lt t (L*N)) :
    Γ ⊢[PRAAx] lt (quo t N) L ⋏ lt (rem t N) N ⋏ t ≐ quo t N*N+rem t N := by
  have b := bounds L N t ht
  exact .andI b.andE₁ (.andI b.andE₂
    ((div_mod_eq t N).eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))))

#print axioms rowMajor_read
#print axioms rowMajor_at
#print axioms rowMajor_index

end LeanProofs.IPRA.ZB
