import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangleProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductPadding
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Core.BlockSum

/-! # Flattening the strict triangle into a square

At address i m + j take C(i,j) while j < m ∸ (i+1) and the rational
unit thereafter. Split the square into rows and drop each row’s
unit suffix. This works also for an empty square. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLiftChainExchange

open_ipra
open LeanProofs.IPRA.BlockSum (qr_block)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalFiniteProduct (product)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalProductBlocks (block blocks product_blocks)
open RationalProductLaws (ratProd_cut_at)
open private rowBody inst2_rowBody triBody from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
open private triBody_at from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangleProduct

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

def triangleSlot (C : PTm 3) (i j m x : PTm n) :=
  sel (ltBit j (monus m (succ i))) (inst3 C i j x) scalarOne

ipra_subst triangleSlot [sel,subst_ltBit,subst_inst3,subst_scalarOne]

def flatTriangle (C : PTm 3) : PTm 2 :=
  let m := fstT (var 1)
  triangleSlot C (quo (var 0) m) (rem (var 0) m) m (sndT (var 1))

theorem flat_at (C : PTm 3) (r m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (flatTriangle C) r (pairT m x) ≐ triangleSlot C (quo r m) (rem r m) m x := by
  unfold flatTriangle
  rw [inst2,subst_triangleSlot]
  simp only [quo,rem,subst_ap2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_triangleSlot]

theorem flat_at_pair (C : PTm 3) (i x : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 (flatTriangle C) (i*m+j) (pairT m x) ≐ triangleSlot C i j m x := by
  have qr := qr_block (i := i) (Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)) hj
  refine (flat_at C _ _ _).eqTrans ?_
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_triangleSlot]

theorem flat_active (C : PTm 3) (x : PTm n) (h : Γ ⊢[PRAAx] lt j (monus m (succ i))) :
    Γ ⊢[PRAAx] inst2 (flatTriangle C) (i*m+j) (pairT m x) ≐ inst3 C i j x :=
  (flat_at_pair C i x (lt_of_lt_of_le h (Common.monus_le_self _ _))).eqTrans
    (sel_one ((lt_bit_one_iff _ _).iffMpr h))

theorem flat_pad (C : PTm 3) (x : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] le (monus m (succ i)) j) :
    Γ ⊢[PRAAx] inst2 (flatTriangle C) (i*m+j) (pairT m x) ≐ scalarOne := by
  refine (flat_at_pair C i x hj).eqTrans (sel_zero ?_)
  refine .orE (lt_bit_cases _ _) Prf.hyp0 ?_
  exact le_lt_absurd _ h.wk ((lt_bit_one_iff _ _).iffMp Prf.hyp0)

private theorem row_block (C : PTm 3) (i m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (rowProd C i (monus m (succ i)) x)
      (block (flatTriangle C) i m (pairT m x)) := by
  let f := offB (flatTriangle C)
  let y := pairT (i*m) (pairT m x)
  refine rationalEq_trans (ratProd_congr_bounded (rowBody C) f _ (pairT i x) y ?_)
    (rationalEq_symm (ratProd_cut_at f y (Common.monus_le_self m (succ i)) ?_))
  · ipra_enter [hj] using [y, subst_pairT]
    exact rationalEq_of_eq ((inst2_rowBody C _ _ _).eqTrans
      ((inst2_offB_pair (flatTriangle C) _ _ _).eqTrans (flat_active C _ hj)).eqSymm)
  · ipra_enter [hj, h] using [y, subst_pairT]
    exact rationalEq_of_eq ((inst2_offB_pair (flatTriangle C) _ _ _).eqTrans (flat_pad C _ hj h))

theorem triangle_product (C : PTm 3) (m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (triProd C zero m x)
      (product (flatTriangle C) (m*m) (pairT m x)) := by
  refine product_blocks (f := triBody C) (g := flatTriangle C) (N := m) (b := m)
    (x := pairT zero (pairT m x)) (y := pairT m x) ?_
  unfold blocks
  ipra_enter [_hi] using [subst_pairT]
  exact rationalEq_trans (rationalEq_of_eq (triBody_at C _ _ _)) (row_block C _ _ _)

#print axioms flat_at
#print axioms flat_at_pair
#print axioms flat_active
#print axioms flat_pad
#print axioms triangle_product

end LeanProofs.IPRA.Analysis.RationalLiftChainExchange
