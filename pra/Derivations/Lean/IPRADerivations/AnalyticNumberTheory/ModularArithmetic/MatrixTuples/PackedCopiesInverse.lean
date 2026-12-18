import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Left inverses on direct sums of square residue matrices -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d r k A B X : PTm n}

theorem left_restore (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] mul p d d d B A ≐ unit p d) (hx : Γ ⊢[PRAAx] lt X (size p d k)) :
    Γ ⊢[PRAAx] mul p d d k B (mul p d d k A X) ≐ X :=
  (mul_assoc _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqSymm.eqTrans
    ((mul_eq _ _ _ _ h (.eqRefl _)).eqTrans (unit_mul hp hx))

theorem copies_restore (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] mul p d d d B A ≐ unit p d) (hx : Γ ⊢[PRAAx] lt X (size p (d*r) k)) :
    Γ ⊢[PRAAx] mul p (d*r) (d*r) k (copies p d r B) (mul p (d*r) (d*r) k (copies p d r A) X) ≐ X := by
  have h₁ := le_trans Common.one_le_two hp
  refine ext_blocks h₁ hd (mul_lt _ _ _ _ _ h₁) hx ?_
  unfold agreeBlocks
  ipra_enter [hl] with [hp,hd,h,h₁] using [subst_rowBlock,subst_mul,subst_copies,subst_unit]
  exact (rowBlock_copies_mul _ _ _ h₁ hd hl).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (rowBlock_copies_mul _ _ _ h₁ hd hl)).eqTrans
      (left_restore hp h (rowBlock_lt _ _ _ _ _ h₁)))

theorem copies_inverse (r : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] mul p d d d B A ≐ unit p d) :
    Γ ⊢[PRAAx] mul p (d*r) (d*r) (d*r) (copies p d r B) (copies p d r A) ≐ unit p (d*r) := by
  have h₁ := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (.eqRefl _) (mul_unit hp (copies_lt _ _ _ h₁)).eqSymm).eqTrans
    (copies_restore hp hd h (unit_lt _ h₁))

#print axioms left_restore
#print axioms copies_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
