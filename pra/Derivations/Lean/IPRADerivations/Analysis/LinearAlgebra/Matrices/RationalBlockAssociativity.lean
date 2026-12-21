import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackPartition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Core.Chain

/-! # Regrouping rational blocks

Horizontal and vertical partitions give the same three rows of a block
diagonal matrix after regrouping. The total dimension is an object-language
term, so the final step also transports the row widths.
-/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalBlockPartitions

open_ipra
open RationalBlockMatrices (hcatMat vcatMat blockDiagMat subst_vcatMat)
open RationalBlockTriangular (matEq_hcatMat matEq_vcatMat)
open RationalMatrixAlgebra
  (integralRect integralRect_congr matEq subst_matEq matEq_congr matEq_refl matEq_symm matEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rectangular matrix equality transfers across equal dimension terms. -/
theorem matEq_dim_congr {A B M M' N N' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hAB : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq A B M' N' :=
  matEq_congr (.eqRefl A) (.eqRefl B) hM hN hAB

theorem integralRect_dim_congr {p A M M' N N' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p A M' N' :=
  integralRect_congr (.eqRefl p) (.eqRefl A) hM hN hA

/-- Associativity of horizontal block concatenation. -/
theorem hcatMat_assoc (A B C M a b c : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (hcatMat A B M a b) C M (a + b) c)
      (hcatMat A (hcatMat B C M b c) M a (b + c)) M ((a + b) + c) :=
  RationalRowPartition.assoc A B C M a b c

/-- Associativity of vertical block concatenation. -/
theorem vcatMat_assoc (A B C a b c N : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat (vcatMat A B a b N) C (a + b) c N)
      (vcatMat A (vcatMat B C b c N) a (b + c) N) ((a + b) + c) N :=
  RationalStackPartition.assoc A B C a b c N

/-- Block-diagonal associativity under explicit index sums `(a + b) + c ≐ a + (b + c)`. -/
theorem blockDiagMat_assoc (A B C a b c : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat (blockDiagMat A B a b) C (a + b) c)
      (blockDiagMat A (blockDiagMat B C b c) a (b + c)) ((a + b) + c) ((a + b) + c) := by
  -- Split the outer zeros along the first two rows and columns.
  refine matEq_trans (block_rows (blockDiagMat A B a b) C (a+b) c) ?_
  refine matEq_trans (matEq_vcatMat
    (matEq_hcatMat (block_rows A B a b) (matEq_symm (vcatMat_zeroMat a b c)))
    (matEq_hcatMat (matEq_symm (hcatMat_zeroMat c a b)) (matEq_refl C c c))) ?_
  -- Expose three rows and regroup their columns.
  refine matEq_trans (matEq_vcatMat (interchange _ _ _ _ a b (a+b) c)
    (hcatMat_assoc _ _ C c a b c)) ?_
  refine matEq_trans (matEq_vcatMat
    (matEq_vcatMat (hcatMat_assoc A _ _ a a b c) (hcatMat_assoc _ B _ b a b c))
    (matEq_refl _ _ _)) ?_
  refine matEq_trans (vcatMat_assoc _ _ _ a b c ((a+b)+c)) ?_
  ipra_rw [add_assoc a b c] using [subst_matEq, subst_vcatMat]
  -- The final two rows form the lower-right block.
  refine matEq_trans ?_ (matEq_symm (block_rows A (blockDiagMat B C b c) a (b+c)))
  refine matEq_vcatMat (matEq_hcatMat (matEq_refl _ _ _) (hcatMat_zeroMat a b c)) ?_
  exact matEq_trans (matEq_symm (interchange _ _ _ _ b c a (b+c)))
    (matEq_hcatMat (vcatMat_zeroMat b c a) (matEq_symm (block_rows B C b c)))

#print axioms matEq_dim_congr
#print axioms integralRect_dim_congr
#print axioms hcatMat_assoc
#print axioms vcatMat_assoc
#print axioms blockDiagMat_assoc

end LeanProofs.IPRA.Analysis.RationalBlockPartitions
