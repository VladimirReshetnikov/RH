import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding

/-! # Finite products of rational codes

The fold starts at one and multiplies by the factor at each successive index.
`product` and `ratProd` name the same code. In particular, no hypothesis about
the factors being in normal form is needed for their recursion equations.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open RationalGaussianEmbedding (scalarOne)
open RationalArithmetic (multiply multiply_guard guard_congr)
open RationalNormalForm (wellFormed normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productStep (t : PTm 2) : PTm 3 := multiply (var 1) (inst2 t (var 0) (var 2))
def productF (t : PTm 2) : PR 2 := rec2 (scalarOne : PTm 1) (productStep t)
def product (t : PTm 2) (N x : PTm n) : PTm n := ap2 (productF t) N x
ipra_subst product

theorem product_zero (t : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] product t zero x ≐ scalarOne := by
  simpa only [product,productF,RationalGaussianEmbedding.subst_scalarOne] using
    rec2_zero (Γ := Γ) (scalarOne : PTm 1) (productStep t) x

theorem product_succ (t : PTm 2) (N x : PTm n) : Γ ⊢[PRAAx]
    product t (succ N) x ≐ multiply (product t N x) (inst2 t N x) := by
  simpa only [product,productF,productStep,RationalArithmetic.subst_multiply,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
      rec2_succ (Γ := Γ) (scalarOne : PTm 1) (productStep t) N x

theorem product_well_formed (t : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] wellFormed (product t N x) := by
  refine .orE (zero_or_succ N) ?_ ?_
  · exact guard_congr ((congrAp2 (productF t) Prf.hyp0 (.eqRefl x)).eqTrans (product_zero _ _))
      (normalize_well_formed _ _ (le_refl one))
  · exact guard_congr ((congrAp2 (productF t) Prf.hyp0 (.eqRefl x)).eqTrans (product_succ _ _ _))
      (multiply_guard _ _)

/-- Primitive-recursive rational finite product `∏_{k < N} f(k, x)`.
In `rec2 (scalarOne) step`, `var 0 = k`, `var 1 = acc`, `var 2 = x`. -/
def ratProdF (f : PTm 2) : PR 2 :=
  productF f

def ratProd (f : PTm 2) (N x : PTm n) : PTm n :=
  product f N x

ipra_subst ratProd [subst_product]

theorem ratProd_zero (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] ratProd f zero x ≐ scalarOne :=
  product_zero f x

theorem ratProd_succ (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] ratProd f (succ k) x ≐ multiply (ratProd f k x) (inst2 f k x) :=
  product_succ f k x

theorem ratProd_congr {f : PTm 2} {N N' x x' : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ N') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] ratProd f N x ≐ ratProd f N' x' :=
  congrAp2 (ratProdF f) hN hx

#print axioms product_zero
#print axioms product_succ
#print axioms product_well_formed
#print axioms ratProd_congr

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
