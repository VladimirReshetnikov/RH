import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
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
open RationalDivision (rationalEq_of_eq multiply_rationalEq_congr multiply_one_right)
open RationalNormalForm (normalize_fixed_point)
open RationalFiniteProduct (product_well_formed product productF subst_product product_zero product_succ)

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

theorem product_mul_one (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] multiply (product f N x) RationalGaussianEmbedding.scalarOne ≐ product f N x :=
  (multiply_one_right _).eqTrans (normalize_fixed_point _ (product_well_formed f N x))

theorem split_product_code (f : PTm 2) (N M x : PTm n) :
    Γ ⊢[PRAAx] product f (N+M) x ≐
      multiply (product f N x) (product (offB f) M (pairT N x)) := by
  ipra_induct M using [subst_product, subst_multiply]
  · exact ipra_chain [congrAp2 (productF f) (add_zero N) (.eqRefl x), (product_mul_one f N x).eqSymm,
      multiply_congr (.eqRefl _) (product_zero (offB f) _).eqSymm]
  · ipra_step [ih] using [subst_product, subst_multiply]
    refine ipra_chain [congrAp2 (productF f) (add_succ _ _) (.eqRefl _), product_succ f _ _,
      multiply_congr ih (.eqRefl _), multiply_associative _ _ _, multiply_congr (.eqRefl _) ?_]
    exact (multiply_congr (.eqRefl _) (inst2_offB_pair f _ _ _).eqSymm).eqTrans
      (product_succ (offB f) _ _).eqSymm

theorem split_product (f : PTm 2) (N M x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (product f (N+M) x)
      (multiply (product f N x) (product (offB f) M (pairT N x))) :=
  rationalEq_of_eq (split_product_code f N M x)

theorem product_blocks_code (h : Γ ⊢[PRAAx] blocks f g N b x y) :
    Γ ⊢[PRAAx] product f N x ≐ product g (N*b) y := by
  ipra_induct_upto N using [subst_product]
  · exact ipra_chain [product_zero f x, (product_zero g y).eqSymm,
      congrAp2 (productF g) (zero_mul b).eqSymm (.eqRefl y)]
  · ipra_step [ih, hi] using [subst_product]
    exact ipra_chain [product_succ f _ _,
      multiply_rationalEq_congr (rationalEq_of_eq ih) (h.allOpen.wk.wk.impE hi),
      (split_product_code g _ _ _).eqSymm, congrAp2 (productF g) (succ_mul _ _).eqSymm (.eqRefl _)]

theorem product_blocks (h : Γ ⊢[PRAAx] blocks f g N b x y) :
    Γ ⊢[PRAAx] rationalEq (product f N x) (product g (N*b) y) :=
  rationalEq_of_eq (product_blocks_code h)

#print axioms split_product_code
#print axioms product_blocks_code
#print axioms block_at
#print axioms split_product
#print axioms product_blocks

end LeanProofs.IPRA.Analysis.RationalProductBlocks
