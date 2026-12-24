import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialProduct
import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector

/-! # Moving a binomial transform between two cyclic factors

Expand the second factor in each term of the product. The resulting
pairs of indices fill the same triangle in either order. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (rowBody row_entry)
open RationalBinomial (transform transformedRows transposeAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d c : PTm n}

def translate (g : PTm 2) : PTm 2 :=
  binomialVector g (fstT (var 1)) (var 0) (sndT (var 1))

theorem translate_at (g : PTm 2) (d i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (translate g) i (pairT d y) ≐ binomialVector g d i y := by
  ipra_eval! [translate,subst_binomialVector]

theorem grid_row (f g : PTm 2) (d c m x y i : PTm n) :
    Γ ⊢[PRAAx] coord d (inst2 f i x) (binomialVector g d m y) c ≐
      transform (rowBody (grid f g)) m (pairT i (args d c x y)) := by
  refine binomial_product_at g (rowBody (grid f g)) (cyclicTensor d) d _ m _ _ c ?_
  ipra_bind j _hj shifting [d,c,x,y,i] using [subst_cyclicTensor,subst_inst2,subst_pairT,subst_args]
  rw [← GaussianRationalFubini.row_body_at]
  exact (row_entry (grid f g) i' j (args d' c' x' y')).eqTrans (grid_at f g _ _ _ _ _ _)

theorem rows (f g : PTm 2) (d c m x y : PTm n) :
    Γ ⊢[PRAAx] transformedRows (grid f g) (diagonal f (translate g)) m
      (args d c x y) (pairT m (args d c x (pairT d y))) := by
  unfold transformedRows
  ipra_bind i _hi shifting [d,c,m,x,y] using [subst_pairT,subst_args]
  exact ipra_chain [
    diagonal_at f (translate g) d' c' m' x' (pairT d' y') i,
    coord_congr (.eqRefl _) (translate_at g d' _ y'),
    grid_row f g d' c' _ x' y' i]

theorem product_translate (f g : PTm 2) (m x y : PTm n) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] product f (translate g) d c m x (pairT d y) ≐
      product g (translate f) d c m y (pairT d x) := by
  refine RationalBinomial.exchange _ _ _ _ _ _ _ _ _ (rows f g d c m x y) (rows g f d c m y x) ?_
  unfold transposeAt
  ipra_bind j _hj, i _hi with [hc] shifting [d,c,x,y] using [subst_args,subst_inst3]
  exact ipra_chain [grid_at f g d' c' x' y' i j, coord_comm _ _ hc,
    ← grid_at g f d' c' y' x' j i]

#print axioms translate_at
#print axioms grid_row
#print axioms rows
#print axioms product_translate

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial
