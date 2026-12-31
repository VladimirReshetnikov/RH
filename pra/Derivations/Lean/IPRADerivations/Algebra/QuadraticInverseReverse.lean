import IPRADerivations.Algebra.QuadraticInverseEquality
import IPRADerivations.Algebra.QuadraticMatrixInverse
import IPRADerivations.Algebra.QuadraticResidueAction

/-! # Reversing a one-sided inverse over a finite quadratic order

If AB acts as the identity, then B acts injectively on the finite
set of residue columns. Hence BA fixes every column. Evaluating at
the coordinate vectors gives the reverse matrix identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedLeftInv bounded_right_of_left_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_rows_action (A B V : QBody) (a b : ZT n) (K N L x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] inverseRows A B a b (ZT.ofNat one) K N x y) :
    Γ ⊢[PRAAx] rectMod (A.mul (B.mul V)) V K N L (mulArgs a b N x (mulArgs a b N y z)) z := by
  unfold rectMod
  ipra_enter [hi,_hj] with [hk,h] using [subst_inverseRows,ZT.subst_ofNat,mulArgs,subst_args,subst_pairT]
  have r := inverse_rows_at A B _ _ _ _ _ _ _ _ h hi
  exact congr_trans (congr_of_eq hk (mul_at A (B.mul V) _ _ _ _ _ _ _))
    (congr_trans (basis_product A B V _ _ _ _ _ _ _ _ _ _ _ _ hk hi r)
      (congr_of_eq hk (qt_scale_one _)))

theorem residue_action_left (A B : QBody) (a b : ZT n) (K N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] inverseRows A B a b (ZT.ofNat one) K N x y) :
    Γ ⊢[PRAAx] boundedLeftInv (residueAction B) (residueAction A) (columnLimit K N)
      (residueActionArgs a b K N y) (residueActionArgs a b K N x) := by
  unfold boundedLeftInv
  ipra_enter [hw] with [hk,h] using
    [subst_inverseRows,ZT.subst_ofNat,subst_columnLimit,subst_residueActionArgs]
  ipra_scope w sh Δ shifting [K,N,x,y]
  let z := residueArgs K' one w
  have e := inverse_rows_action A B residueMatrix (liftZ a) (liftZ b) K' N' one x' y' z hk h
  refine (congrInst2 _ (residue_action_at B _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (residue_action_pack A (B.mul residueMatrix) _ _ _ _ _ _ hk).eqTrans
    ((pack_residues_eq _ _ _ _ _ _ _ hk e).eqTrans (pack_residue_matrix _ _ _ _ hk hw))

theorem reverse_action_column (A B V : QBody) (a b : ZT n) (K N x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] inverseRows A B a b (ZT.ofNat one) K N x y) :
    Γ ⊢[PRAAx] rectMod (B.mul (A.mul V)) V K N one (mulArgs a b N y (mulArgs a b N x z)) z := by
  have e := bounded_right_of_left_at _ _ _ _ _ _
    (residue_action_range B a b K N y hk) (residue_action_left A B a b K N x y hk h)
    (pack_residues V K N one z hk).andE₁
  refine (pack_residues_iff _ _ _ _ _ _ _ hk).iffMp ?_
  have r := congrInst2 (residueAction B) (residue_action_pack A V a b K N x z hk)
    (.eqRefl (residueActionArgs a b K N y))
  exact (r.eqTrans (residue_action_pack B (A.mul V) _ _ _ _ _ _ hk)).eqSymm.eqTrans e.andE₂

private theorem reverse_entry (A B : QBody) (a b : ZT n) (K N x y i j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] inverseRows A B a b (ZT.ofNat one) K N x y) :
    Γ ⊢[PRAAx] congr (product B A a b N i j y x) (selector (ZT.ofNat one) i j) K := by
  let V := localSelector.transpose
  let z := selectorArgs (ZT.ofNat one) j
  have r := reverse_action_column A B V a b K N x y z hk h
  have c := rect_mod_at _ _ _ _ _ _ _ i zero r hi (le_refl one)
  have u := product_unit_column (Γ := Γ) (B.mul A) V a b N i zero j (mulArgs a b N y x) z hj (by
    refine .allImpI ?_
    simp only [z,selectorArgs,Syn.shift,subst_pairT,ZT.ofNat,one,PTm.subst_zero,PTm.subst_succ]
    exact qt_trans (transpose_at localSelector _ _ _) (local_selector_at (ZT.ofNat one) _ _ _))
  have f := qt_trans (mul_at B (A.mul V) a b N i zero y (mulArgs a b N x z))
    (qt_trans (product_assoc B A V a b N N i zero y x z) (qt_trans u (mul_at B A a b N i j y x)))
  refine congr_trans (congr_symm (congr_of_eq hk f)) (congr_trans c (congr_of_eq hk ?_))
  exact qt_trans (transpose_at localSelector _ _ _)
    (qt_trans (local_selector_at (ZT.ofNat one) _ _ _) (selector_symm _ _ _))

theorem inverse_rows_reverse (A B : QBody) (a b : ZT n) (K N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] inverseRows A B a b (ZT.ofNat one) K N x y) :
    Γ ⊢[PRAAx] inverseRows B A a b (ZT.ofNat one) K N y x := by
  unfold inverseRows basisRow
  ipra_enter [hi,hj] with [hk,h] using [subst_inverseRows,ZT.subst_ofNat]
  exact reverse_entry A B _ _ _ _ _ _ _ _ hk hi hj h

#print axioms inverse_rows_action
#print axioms residue_action_left
#print axioms reverse_action_column
#print axioms inverse_rows_reverse

end LeanProofs.IPRA.QBody
