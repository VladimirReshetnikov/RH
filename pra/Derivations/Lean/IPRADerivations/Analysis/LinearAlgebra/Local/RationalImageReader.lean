import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedProjection

/-! # Reading the integral projection from the column image

For C = L P the dual construction gives Cᵀ S = R. Consequently
the integral test matrix Rᵀ is obtained by applying Sᵀ L to P. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalIndependentColumns (reader coordinates subst_reader subst_coordinates)
open RationalLevelBasis (basis subst_basis unscale)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dual (C q m : PTm n) := transpose (basis (cleared C q m) q m (denom C q m)) q q

def readMap (P b m : PTm n) :=
  let q := rank P b m
  let C := coordinates (identityMat b) P b m q
  matMul (dual C q m) (reader (identityMat b) P b m q) q q b

ipra_subst dual [subst_transpose,subst_basis,subst_cleared,subst_denom]
ipra_subst readMap [subst_matMul,subst_dual,subst_coordinates,subst_reader,subst_rank,subst_identityMat]

theorem dual_tests (C q m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (dual C q m) C q q m) (tests C q m) q m := by
  have hn := RationalMatrixDenominator.positive (Γ := Γ) (transpose C q m) m q
  have iw := RationalMatrixDenominator.integer (Γ := Γ) (transpose C q m) m q
  have cs := unscale hn (RationalLevelBasis.spec iw hn (le_refl m)).andE₁
  exact matEq_trans (matMul_congr_right _ q q m (matEq_symm (transpose_transpose C q m)))
    (matEq_trans (matEq_symm (transpose_matMul _ _ m q q)) (transpose_congr_matEq cs))

theorem read (P b m : PTm n) :
    let q := rank P b m
    Γ ⊢[PRAAx] matEq (matMul (readMap P b m) P q b m) (map P b m) q m :=
  matEq_trans (matMul_assoc _ _ P _ _ b m) (dual_tests _ _ m)

#print axioms read

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
