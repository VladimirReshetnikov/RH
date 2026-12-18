import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumSplit

/-! # Regrouping a rational product into consecutive blocks

Both products start with the rational unit. In particular the theorem
allows empty blocks, an empty collection of blocks, and zero factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Analysis.RationalProductBlocks

open_ipra
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_multiply_congr
  rationalEq_recode multiply_one_right)
open RationalScalarDeterminantGaussianEmbedding (product productF subst_product product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {N b x y i : PTm n}

def block (g : PTm 2) (i b y : PTm n) := product (offB g) b (pairT (i*b) y)

def blocks (f g : PTm 2) (N b x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ rationalEq (inst2 f (var 0) (Syn.shift x))
    (block g (var 0) (Syn.shift b) (Syn.shift y)))

ipra_subst block [subst_product,subst_pairT]
ipra_subst blocks [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_inst2,subst_block]

theorem block_at (h : Γ ⊢[PRAAx] blocks f g N b x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (inst2 f i x) (block g i b y) := by
  ipra_elim h at i with [hi] using [blocks,subst_rationalEq,subst_inst2,subst_block]

private theorem split_step (f : PTm 2) (N M x : PTm n)
    (ih : Γ ⊢[PRAAx] rationalEq (product f (N+M) x)
      (multiply (product f N x) (product (offB f) M (pairT N x)))) :
    Γ ⊢[PRAAx] rationalEq (product f (N+succ M) x)
      (multiply (product f N x) (product (offB f) (succ M) (pairT N x))) := by
  have a := (congrAp2 (Γ := Γ) (productF f) (add_succ N M) (.eqRefl x)).eqTrans
    (product_succ f (N+M) x)
  have b := (product_succ (Γ := Γ) (offB f) M (pairT N x)).eqTrans
    (multiply_congr (.eqRefl _) (inst2_offB_pair f M N x))
  exact rationalEq_trans (rationalEq_of_eq a)
    (rationalEq_trans (rationalEq_multiply_congr ih (RationalDivision.rationalEq_refl _))
      (rationalEq_of_eq ((multiply_associative _ _ _).eqTrans (multiply_congr (.eqRefl _) b.eqSymm))))

theorem split_product (f : PTm 2) (N M x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (product f (N+M) x)
      (multiply (product f N x) (product (offB f) M (pairT N x))) := by
  ipra_induct M (trivial) using [subst_rationalEq,subst_product,subst_multiply]
  · have a := congrAp2 (Γ := Γ) (productF f) (add_zero N) (.eqRefl x)
    have b := (multiply_congr (.eqRefl (product f N x)) (product_zero (Γ := Γ) (offB f) (pairT N x))).eqTrans
      (multiply_one_right _)
    exact rationalEq_trans (rationalEq_of_eq a)
      (rationalEq_symm (rationalEq_trans (rationalEq_of_eq b) (rationalEq_recode _)))
  · ipra_step [ih] using [subst_rationalEq,subst_product,subst_multiply]
    exact split_step f _ _ _ ih

theorem product_blocks (h : Γ ⊢[PRAAx] blocks f g N b x y) :
    Γ ⊢[PRAAx] rationalEq (product f N x) (product g (N*b) y) := by
  ipra_induct_upto N (trivial) using [subst_rationalEq,subst_product]
  · exact rationalEq_of_eq ((product_zero f x).eqTrans
      ((congrAp2 (productF g) (zero_mul b) (.eqRefl y)).eqTrans (product_zero g y)).eqSymm)
  · ipra_step [ih,hi] using [subst_rationalEq,subst_product]
    have a := rationalEq_multiply_congr ih (h.allOpen.wk.wk.impE hi)
    refine rationalEq_trans (rationalEq_of_eq (product_succ f _ _)) (rationalEq_trans a ?_)
    refine rationalEq_symm (rationalEq_trans (rationalEq_of_eq
      (congrAp2 (productF g) (succ_mul _ _) (.eqRefl _))) ?_)
    exact split_product g _ _ _

#print axioms block_at
#print axioms split_product
#print axioms product_blocks

end LeanProofs.IPRA.Analysis.RationalProductBlocks
