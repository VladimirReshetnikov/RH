import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorRowAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepresentativeList

/-! # Separating a fixed tensor from the remaining row factors

Suppose a map A evaluated at U has right factors indexed by
the component and the second tensor coordinate. Fixing the first
vector x and depositing the result into component i then changes
only the matrix to the left of those factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2190000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_matMul)
open RationalRowProducts (actRows transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i c b r m k p d z A G U L D : PTm n}
  {S : PTm 2}

def first (x D c i r b p : PTm n) :=
  matMul (inject c b i)
    (matMul (transpose (insert x r b) (r*b) b) D b (r*b) p) (c*b) b p

ipra_subst first [subst_matMul,subst_inject,subst_transpose,subst_insert,PTm.subst_mul]

def fullTable (S : PTm 2) (D i r b p d z : PTm n) :=
  actRows (periodic (onBlock S)) D (r*b) p d (pairT b (pairT (i*b) z))

ipra_subst fullTable [RationalRowProducts.subst_actRows,subst_pairT,PTm.subst_mul]

theorem first_action (S : PTm 2) (x D r b p d z : PTm n) (hi : Γ ⊢[PRAAx] lt i c) :
    Γ ⊢[PRAAx] matEq
      (matMul (inject c b i) (matMul (transpose (insert x r b) (r*b) b)
        (fullTable S D i r b p d z) b (r*b) d) (c*b) b d)
      (actRows S (first x D c i r b p) (c*b) p d z) (c*b) d :=
  matEq_trans (matMul_congr_right _ _ _ _ (transfer D p d
    (contraction_carries (onBlock S) x r b (pairT (i*b) z))))
    (transfer _ _ _ (inject_carries S b z hi))

theorem fixed_pairing (x : PTm n) (hi : Γ ⊢[PRAAx] lt i c)
    (pair : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose A m (r*b)) G (r*b) m m) U (r*b) m k)
      (matMul (fullTable S D i r b p d z) L (r*b) d k) (r*b) k) :
    Γ ⊢[PRAAx] matEq
      (matMul (inject c b i)
        (matMul (matMul (transpose (matMul A (insert x r b) m (r*b) b) m b) G b m m) U b m k)
        (c*b) b k)
      (matMul (actRows S (first x D c i r b p) (c*b) p d z) L (c*b) d k) (c*b) k := by
  ipra_mat_mul [transpose_matMul A (insert x r b) m (r*b) b, pair, first_action S x D r b p d z hi]

#print axioms first_action
#print axioms fixed_pairing

end LeanProofs.IPRA.Analysis.RationalTensorColumn
