import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHalfGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedPairing

/-! # Symmetrize a two-sided factorization over the rationals -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (border_abs)
open RationalCoupled (double_matrix)
open RationalKernelProduct (scalar_rows cancel_left)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matAdd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M Q C Z k m : PTm n}

private theorem shuffle (A B U V m : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B m m) (matAdd U V m m) m m)
      (matAdd (matAdd A U m m) (matAdd B V m m) m m) m m := by
  have swap := matEq_trans (matEq_symm (matAdd_assoc (Γ := Γ) B U V m m))
    (matEq_trans (matAdd_congr_matEq (matAdd_comm B U m m) (matEq_refl _ _ _)) (matAdd_assoc U B V m m))
  exact matEq_trans (matAdd_assoc A B _ m m)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) swap) (matEq_symm (matAdd_assoc A U _ m m)))

private theorem flip (A B k m : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matMul (transpose A k m) B m k m) m m)
      (matMul (transpose B k m) A m k m) m m :=
  matEq_trans (transpose_matMul _ B m k m)
    (matMul_congr_right _ m k m (transpose_transpose A k m))

def averageRows (C Z k m : PTm n) := halfRows (identityMat k) (matAdd C Z k m) k m

theorem symmetrize (sym : Γ ⊢[PRAAx] matEq (transpose M m m) M m m)
    (eq : Γ ⊢[PRAAx] matEq M (matAdd (matMul (transpose Q k m) C m k m)
      (matMul (transpose Z k m) Q m k m) m m) m m) :
    Γ ⊢[PRAAx] matEq M (symPair Q (averageRows C Z k m) k m) m m := by
  let L := averageRows C Z k m
  let T := transpose Q k m
  let X := matMul T L m k m
  let Y := matMul (transpose L k m) Q m k m
  have twice := matEq_trans (double_rows (Γ := Γ) (identityMat k) (matAdd C Z k m) k m)
    (matMul_id_left _ k m)
  have left := matEq_trans (matEq_symm (matMul_add_right T L L m k m))
    (matEq_trans (matMul_congr_right T m k m twice) (matMul_add_right T C Z m k m))
  have f := flip (Γ := Γ) Q L k m
  have right := matEq_trans (matEq_symm (matAdd_congr_matEq f f))
    (matEq_trans (matEq_symm (transpose_matAdd X X m m))
      (matEq_trans (transpose_congr_matEq left)
        (matEq_trans (transpose_matAdd _ _ m m)
          (matAdd_congr_matEq (flip Q C k m) (flip Q Z k m)))))
  have rev := matEq_trans (matEq_trans (matEq_symm sym) (transpose_congr_matEq eq))
    (matEq_trans (transpose_matAdd _ _ m m)
      (matEq_trans (matAdd_congr_matEq (flip Q C k m) (flip Z Q k m)) (matAdd_comm _ _ m m)))
  have both := matEq_trans (shuffle (Γ := Γ) X Y X Y m)
    (matEq_trans (matAdd_congr_matEq left (matEq_trans right (matAdd_comm _ _ m m)))
      (matEq_trans (shuffle _ _ _ _ m) (matEq_symm (matAdd_congr_matEq eq rev))))
  have nz := nonzero_of_abs (pw_one_le (Γ := Γ) Common.one_le_two m) (border_abs two m)
  have add (P : PTm n) := matEq_trans (scalar_rows (Γ := Γ) two P m m) (double_matrix P m m)
  exact cancel_left nz (matEq_trans (add M) (matEq_symm (matEq_trans (add _) both)))

#print axioms symmetrize

end LeanProofs.IPRA.Analysis.RationalMetricGraph
