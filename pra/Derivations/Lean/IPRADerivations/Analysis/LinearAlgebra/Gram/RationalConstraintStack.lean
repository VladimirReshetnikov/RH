import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect

/-! # Stacking constraints represented by a common form -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (matEq_vcatMat transpose_hcatMat matMul_vcat_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y G d r s : PTm n}

theorem constraint_stack (x z : Coordinates n)
    (hx : Γ ⊢[PRAAx] matEq x.constraint (matMul (transpose X d r) G r d d) r d)
    (hz : Γ ⊢[PRAAx] matEq z.constraint (matMul (transpose Y d s) G s d d) s d) :
    Γ ⊢[PRAAx] matEq (x.system z r s d)
      (matMul (transpose (hcatMat X Y d r s) d (r+s)) G (r+s) d d) (r+s) d :=
  matEq_trans (matEq_vcatMat hx hz) (matEq_symm (matEq_trans
    (matMul_congr_left G (r+s) d d (transpose_hcatMat X Y d r s))
    (matMul_vcat_left _ _ G r s d d)))

#print axioms constraint_stack

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
