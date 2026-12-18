import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankTransport

/-! # Tensor products with a prescribed row enumeration

The product interval may have a different expression for its size
and a different order. Reindexing it preserves the rank formula. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalKroneckerProduct

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedRank rank_permuted rank_kron rank_identity)
open RationalMatrixAlgebra
open RationalPermutationMatrix (matrix subst_matrix)
open RationalPermutationSum (permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm 2} {z N m d : PTm n}

def liftPair (p : PTm 2) (z N A B m k d f : PTm n) :=
  matMul (matrix p N z) (matKron A B m k d f) N N (k*f)

ipra_subst liftPair [subst_matMul,subst_matrix,subst_matKron]

theorem liftPair_at {i j a b k f : PTm n} (A B m : PTm n)
    (perm : Γ ⊢[PRAAx] permutes p q N z)
    (row : Γ ⊢[PRAAx] inst2 p i z ≐ a*d+b)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j (k*f))
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b d) :
    Γ ⊢[PRAAx] rationalEq (cell (liftPair p z N A B m k d f) i j)
      (multiply (cell A a (quo j f)) (cell B b (rem j f))) := by
  have eq := row.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have qr := div_mod_unique_at (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hb)) eq hb
  refine rationalEq_trans (RationalPermutationMatrix.mul_at _ perm.andE₁ hi hj) (rationalEq_of_eq ?_)
  refine (matKron_at _ _ _ _ _ _ _ _ (lt_congr eq.eqSymm (.eqRefl _) (kron_lt_mul ha hb)) hj).eqTrans ?_
  exact RationalAlgebra.multiply_congr (cell_congr (.eqRefl _) qr.andE₁ (.eqRefl _))
    (cell_congr (.eqRefl _) qr.andE₂ (.eqRefl _))

theorem rank_lift (A B k f : PTm n) (size : Γ ⊢[PRAAx] N ≐ m*d)
    (perm : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] selectedRank (identityMat N) (liftPair p z N A B m k d f) N (k*f) ≐
      selectedRank (identityMat m) A m k * selectedRank (identityMat d) B d f := by
  refine (rank_permuted _ _ (sym N) (pivots N) perm).eqTrans ?_
  ipra_rw [size] using [subst_identityMat,selectedRank,RationalOrthogonalBasis.subst_absorbRank]
  exact rank_kron A B k f (sym m) (pivots m) (sym d) (pivots d) (sym _) (pivots _)

theorem rank_lift_left (A k : PTm n) (size : Γ ⊢[PRAAx] N ≐ m*d)
    (perm : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] selectedRank (identityMat N) (liftPair p z N A (identityMat d) m k d d) N (k*d)
      ≐ selectedRank (identityMat m) A m k * d :=
  (rank_lift A _ k _ size perm).eqTrans (congrMul (.eqRefl _) (rank_identity _))

theorem rank_lift_right (B f : PTm n) (size : Γ ⊢[PRAAx] N ≐ m*d)
    (perm : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] selectedRank (identityMat N) (liftPair p z N (identityMat m) B m m d f) N (m*f)
      ≐ m * selectedRank (identityMat d) B d f :=
  (rank_lift _ B _ f size perm).eqTrans (congrMul (rank_identity _) (.eqRefl _))

#print axioms liftPair_at
#print axioms rank_lift
#print axioms rank_lift_left
#print axioms rank_lift_right

end LeanProofs.IPRA.Analysis.RationalKroneckerProduct
