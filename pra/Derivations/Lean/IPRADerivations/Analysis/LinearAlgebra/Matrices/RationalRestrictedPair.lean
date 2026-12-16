import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Factoring a pairing determinant on an invariant family

When T Y = Y S, the right factor T of a metric acts through S
on the chosen columns. The left map can be arbitrary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H T Y S m q : PTm n}

theorem restricted_product (L r : PTm n)
    (eq : Γ ⊢[PRAAx] matEq G (matMul H T m m m) m m)
    (act : Γ ⊢[PRAAx] matEq (matMul T Y m m q) (matMul Y S m q q) m q) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L G r m m) Y r m q)
      (matMul (matMul (matMul L H r m m) Y r m q) S r q q) r q := by
  let B := matMul L H r m m
  have left := matEq_trans (matMul_congr_right L r m m eq) (matEq_symm (matMul_assoc L H T r m m m))
  refine matEq_trans (matMul_congr_left Y r m q left) (matEq_trans (matMul_assoc B T Y r m m q) ?_)
  exact matEq_trans (matMul_congr_right B r m q act) (matEq_symm (matMul_assoc B Y S r m q q))

theorem restricted_rows (L : PTm n)
    (eq : Γ ⊢[PRAAx] matEq G (matMul H T m m m) m m)
    (act : Γ ⊢[PRAAx] matEq (matMul T Y m m q) (matMul Y S m q q) m q) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul (matMul L G q m m) Y q m q) q)
      (multiply (determinant (matMul (matMul L H q m m) Y q m q) q) (determinant S q)) :=
  rationalEq_trans (determinant_congr_matEq _ _ q (restricted_product L q eq act))
    (determinant_matMul _ S q)

theorem restricted_pair (X : PTm n)
    (eq : Γ ⊢[PRAAx] matEq G (matMul H T m m m) m m)
    (act : Γ ⊢[PRAAx] matEq (matMul T Y m m q) (matMul Y S m q q) m q) :
    Γ ⊢[PRAAx] rationalEq (determinant (pairing G X Y m q) q)
      (multiply (determinant (pairing H X Y m q) q) (determinant S q)) :=
  restricted_rows (transpose X m q) eq act

#print axioms restricted_rows
#print axioms restricted_pair

end LeanProofs.IPRA.Analysis.RationalBlockRank
