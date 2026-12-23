import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainInclusion
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialSystemRecovery

/-! # Recovering a restricted chain in polynomial coefficient coordinates

One may recover a rational table in every polynomial slot or recover
the entire rational expansion of a table with algebraic entries. In both
cases the same chain tests prove independence after the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open RationalChainVolume (Diagram)
open RationalFullRankSolver (fullColumns full_columns_mul full_of_recovery)
open RationalMatrixAlgebra (matEq matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} (X : Diagram)
  {k E q m x U W F e Q d b v : PTm n}

theorem regular_of_chain_columns (h : Γ ⊢[PRAAx] X.tests k E q m x)
    (nz : Γ ⊢[PRAAx] RationalProductValues.regular X.D m x)
    (cols : Γ ⊢[PRAAx] fullColumns U k v)
    (read : Γ ⊢[PRAAx] recovers F e Q d b v W
      (matMul (X.lifted k E m x) U (X.T.dimAt zero m x) k v) (X.T.dimAt zero m x)) :
    Γ ⊢[PRAAx] regular F e Q d b v :=
  regular_of_recovery (full_columns_mul (X.lifted_full h nz) cols) read

theorem regular_of_chain_slots (h : Γ ⊢[PRAAx] X.tests k E q m x)
    (nz : Γ ⊢[PRAAx] RationalProductValues.regular X.D m x)
    (cols : Γ ⊢[PRAAx] fullColumns U k (v*e))
    (read : Γ ⊢[PRAAx] matEq
      (matMul (X.lifted k E m x) U (X.T.dimAt zero m x) k (v*e))
      (matMul W (system F e Q d b v) (X.T.dimAt zero m x) (b*succ d) (v*e))
      (X.T.dimAt zero m x) (v*e)) :
    Γ ⊢[PRAAx] regular F e Q d b v :=
  full_of_recovery (full_columns_mul (X.lifted_full h nz) cols) read

#print axioms regular_of_chain_columns
#print axioms regular_of_chain_slots

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
