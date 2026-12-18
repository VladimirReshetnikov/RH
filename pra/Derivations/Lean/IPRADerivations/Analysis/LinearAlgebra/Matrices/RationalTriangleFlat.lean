import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangleProduct
import IPRADerivations.Foundations.TwoCoordinateDemandClosure
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.LogicTactics

/-! # Flattening the strict triangle into a square

At address i m + j take C(i,j) while j < m ∸ (i+1) and the rational
unit thereafter. Row prefixes stop accumulating at the end of the
active segment. This works also for an empty square. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLiftChainExchange

open_ipra
open LeanProofs.IPRA.BlockSum (qr_block)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.TwoCoordinateDemandClosure
  (clip subst_clip clip_of_above clip_of_below)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_one_right rationalEq_of_eq rationalEq_recode rationalEq_refl
  rationalEq_multiply_congr rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalScalarDeterminantGaussianEmbedding (productF product subst_product product_zero product_succ)
open private triBody from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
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

private theorem mul_unit (a : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply a scalarOne) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a)

private theorem extend_row (C : PTm 3) (i x : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    let t := monus m (succ i)
    Γ ⊢[PRAAx] rationalEq (multiply (rowProd C i (clip t j) x)
      (inst2 (flatTriangle C) (i*m+j) (pairT m x))) (rowProd C i (clip t (succ j)) x) := by
  intro t
  refine .orE (lt_or_le j t) ?_ ?_
  · have a : lt j t :: Γ ⊢[PRAAx] lt j t := Prf.hyp0
    ipra_rw [flat_active C x a,clip_of_below t j (le_of_lt a),clip_of_below t (succ j) a]
      using [subst_rationalEq,subst_multiply,subst_rowProd]
    exact rationalEq_of_eq (rowProd_succ C i j x).eqSymm
  · have a : le t j :: Γ ⊢[PRAAx] le t j := Prf.hyp0
    ipra_rw [flat_pad C x hj.wk a,clip_of_above t j a,clip_of_above t (succ j)
      (le_trans a (le_succ_self _))] using [subst_rationalEq,subst_multiply,subst_rowProd]
    exact mul_unit _

private theorem row_prefix (C : PTm 3) (i x : PTm n) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] rationalEq (product (flatTriangle C) (i*m+j) (pairT m x))
      (multiply (product (flatTriangle C) (i*m) (pairT m x))
        (rowProd C i (clip (monus m (succ i)) j) x)) := by
  ipra_induct_upto j (trivial) using [subst_rationalEq,subst_product,subst_multiply,subst_rowProd,subst_clip]
  · have e := rowProd_congr (Γ := Γ) C (.eqRefl i)
      (clip_of_below (monus m (succ i)) zero (zero_le _)) (.eqRefl x)
    have d := multiply_congr (.eqRefl (product (flatTriangle C) (i*m) (pairT m x)))
      (e.eqTrans (rowProd_zero C i x))
    exact rationalEq_trans (rationalEq_of_eq (congrAp2 (productF (flatTriangle C))
      (add_zero _) (.eqRefl _))) (rationalEq_symm
        (rationalEq_trans (rationalEq_of_eq d) (mul_unit _)))
  · ipra_step [ih,hi] with [hj] using
      [subst_rationalEq,subst_product,subst_multiply,subst_rowProd,subst_clip]
    ipra_scope r sh Δ
    have e := (congrAp2 (Γ := Δ) (productF (flatTriangle C)) (add_succ (sh i*sh m) r)
      (.eqRefl (pairT (sh m) (sh x)))).eqTrans (product_succ (flatTriangle C) _ _)
    refine rationalEq_trans (rationalEq_of_eq e) ?_
    exact rationalEq_trans (rationalEq_multiply_congr ih (rationalEq_refl _))
      (rationalEq_trans (rationalEq_of_eq (multiply_associative _ _ _))
        (rationalEq_multiply_congr (rationalEq_refl _)
          (extend_row C _ _ (lt_of_lt_of_le hi hj))))

private theorem rows_product (C : PTm 3) (r m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (product (flatTriangle C) (r*m) (pairT m x))
      (ratProd (triBody C) r (pairT zero (pairT m x))) := by
  ipra_induct r (trivial) using [subst_rationalEq,subst_product,subst_ratProd]
  · exact rationalEq_of_eq (((congrAp2 (productF (flatTriangle C)) (zero_mul m)
      (.eqRefl (pairT m x))).eqTrans (product_zero _ _)).eqTrans (ratProd_zero _ _).eqSymm)
  · ipra_step [ih] using [subst_rationalEq,subst_product,subst_ratProd]
    ipra_scope i sh Δ
    have eq := row_prefix (Γ := Δ) C i (sh x) (le_refl (sh m))
    have e := rowProd_congr (Γ := Δ) C (.eqRefl i)
      (clip_of_above (monus (sh m) (succ i)) (sh m) (Common.monus_le_self _ _)) (.eqRefl (sh x))
    have d := e.eqTrans (triBody_at C i (sh m) (sh x)).eqSymm
    refine rationalEq_trans (rationalEq_of_eq (congrAp2 (productF (flatTriangle C))
      (succ_mul i (sh m)) (.eqRefl _))) (rationalEq_trans eq ?_)
    exact rationalEq_trans (rationalEq_multiply_congr ih (rationalEq_of_eq d))
      (rationalEq_of_eq (ratProd_succ _ _ _).eqSymm)

theorem triangle_product (C : PTm 3) (m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (triProd C zero m x)
      (product (flatTriangle C) (m*m) (pairT m x)) :=
  rationalEq_symm (rows_product C m m x)

#print axioms flat_at
#print axioms flat_at_pair
#print axioms flat_active
#print axioms flat_pad
#print axioms triangle_product

end LeanProofs.IPRA.Analysis.RationalLiftChainExchange
