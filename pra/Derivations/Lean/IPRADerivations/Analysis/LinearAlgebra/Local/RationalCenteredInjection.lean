import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComparison

/-! # Distinct centered words give distinct integral columns

Shifting an entry back to its digit depends only on its signed value.
Consequently the encoding respects matrix equality, even when the
entries exceed the box, and it recovers each word below the count. -/

set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalColumnSearch

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential (cB_at)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianRationalGridRounding (shifted)
open GaussianSignedScalar (code_numerator)
open RationalColumnComparison (coord_eq)
open RationalDigitColumns (word_eq)
open RationalIntegerNormalization (positivePart_congr)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d H i j k : PTm n}

private theorem shifted_congr (H : PTm n) {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] shifted a.pos a.neg one H ≐ shifted b.pos b.neg one H :=
  positivePart_congr (a := ⟨a.pos + H*one,a.neg⟩) (b := ⟨b.pos + H*one,b.neg⟩)
    ((add_right_comm a.pos (H*one) b.neg).eqTrans
      ((congrAdd h (.eqRefl _)).eqTrans (add_right_comm b.pos (H*one) a.neg).eqSymm))

theorem index_read_at (H j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] dg (radix H) i (index (read d H j) d H) ≐ dg (radix H) i j := by
  refine (index_at (read_height d H j) hi).eqTrans ?_
  ipra_rw [read_at H j hi,subtract_code] using [subst_shift]
  refine (shifted_congr H (code_numerator ⟨dg (radix H) i j,H⟩)).eqTrans ?_
  exact (congrMonus (congrAdd (.eqRefl _) (Common.mul_one_right H)) (.eqRefl H)).eqTrans
    (add_monus _ H)

theorem index_read (hj : Γ ⊢[PRAAx] lt j (count d H)) :
    Γ ⊢[PRAAx] index (read d H j) d H ≐ j := by
  have same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      dg (Syn.shift (radix H)) (var 0) (Syn.shift (index (read d H j) d H)) ≐
        dg (Syn.shift (radix H)) (var 0) (Syn.shift j)) := by
    ipra_enter [hi] using [dg,subst_radix,subst_index,subst_read]
    exact index_read_at _ _ hi
  exact word_eq (Common.one_le_succ (two*H)) (index_lt (read d H j) d H) hj
    (same.allOpen.wk.impE .hyp0)

theorem index_congr (H : PTm n) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (eq : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] index X d H ≐ index Y d H := by
  unfold index LeanProofs.IPRA.Foundations.FiniteSetExponential.code
  apply sum_congr_bounded
  ipra_enter [hi] with [ix,iy,eq] using [subst_pairT,subst_radix,subst_integerRect,subst_matEq]
  refine (cB_at digits _ _ _).eqTrans (.eqTrans ?_ (cB_at digits _ _ _).eqSymm)
  refine congrMul (congrAp2 remF ?_ (.eqRefl _)) (.eqRefl _)
  exact (digits_at _ _ _).eqTrans
    ((shifted_congr _ (coord_eq ix iy eq hi)).eqTrans (digits_at _ _ _).eqSymm)

theorem read_injective (hj : Γ ⊢[PRAAx] lt j (count d H)) (hk : Γ ⊢[PRAAx] lt k (count d H))
    (eq : Γ ⊢[PRAAx] matEq (read d H j) (read d H k) d one) :
    Γ ⊢[PRAAx] j ≐ k :=
  (index_read hj).eqSymm.eqTrans ((index_congr H (read_integer d H j) (read_integer d H k) eq).eqTrans
    (index_read hk))

#print axioms index_read_at
#print axioms index_read
#print axioms index_congr
#print axioms read_injective

end LeanProofs.IPRA.Analysis.RationalColumnSearch
