import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointBorder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Change of frame after adjoining an identity block

Bordering the endpoints and the witness borders the resulting
transition. The two point codes retain their original common cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (blockDiagMat blockDiagMat_mul determinant_blockDiag_id_right)
open RationalBlockTriangular (matEq_blockDiagMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalNonzero (nonzero_of_rationalEq)
open RationalPositiveDefiniteInverse (ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r A B A' B' γ δ : PTm n}

theorem transport_border_of_matEq
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m))
    (l : Γ ⊢[PRAAx] matEq A' (blockDiagMat A (identityMat r) m r) (m+r) (m+r))
    (s : Γ ⊢[PRAAx] matEq B' (blockDiagMat B (identityMat r) m r) (m+r) (m+r))
    (w : Γ ⊢[PRAAx] matEq δ (blockDiagMat γ (identityMat r) m r) (m+r) (m+r)) :
    Γ ⊢[PRAAx] matEq (transport A' B' δ (m+r))
      (blockDiagMat (transport A B γ m) (identityMat r) m r) (m+r) (m+r) := by
  have ext := nonzero_of_rationalEq nz (determinant_blockDiag_id_right A m r)
  have nz' := nonzero_of_rationalEq ext (determinant_congr_matEq _ _ _ l)
  have mul := matEq_trans (matEq_matMul w s) (blockDiagMat_mul _ _ _ _ _ _)
  have frameMul := matEq_trans (matMul_congr_left
    (blockDiagMat (transport A B γ m) (identityMat r) m r) _ _ (m+r) l)
    (blockDiagMat_mul _ _ _ _ _ _)
  refine RationalKernelProduct.cancel_left nz' (matEq_trans ?_ (matEq_trans mul
    (matEq_trans (matEq_blockDiagMat (matEq_symm ?_) (matEq_refl _ _ _)) (matEq_symm frameMul))))
  · unfold transport frame
    ipra_mat_mul [ratInv_mul_right A' _ nz']
  · unfold transport frame
    ipra_mat_mul [ratInv_mul_right A _ nz]

theorem transport_border
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m))
    (l : Γ ⊢[PRAAx] matEq A' (blockDiagMat A (identityMat r) m r) (m+r) (m+r))
    (s : Γ ⊢[PRAAx] matEq B' (blockDiagMat B (identityMat r) m r) (m+r) (m+r)) :
    Γ ⊢[PRAAx] matEq (transport A' B' (identityMat (m+r)) (m+r))
      (blockDiagMat (transport A B (identityMat m) m) (identityMat r) m r) (m+r) (m+r) :=
  transport_border_of_matEq nz l s (matEq_identityMat_blockDiag m r)

variable {L : PTm 2} {p D t : PTm n}

theorem borderCode_fst (L : PTm 2) (m r D t : PTm n) :
    Γ ⊢[PRAAx] fstT (borderCode L m r D t) ≐ D :=
  pointCode_fst (borderRows L) D (borderArgs m r t)

theorem change_border_at_cutoff (r u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (vt : Γ ⊢[PRAAx] validPoint L m D t) :
    Γ ⊢[PRAAx] matEq (changeAt codeRows p (m+r) D (identityMat (m+r))
      (sndT (borderCode L m r D t)) (sndT (borderCode L m r D u)))
      (blockDiagMat (changeAt L p m D (identityMat m) t u) (identityMat r) m r) (m+r) (m+r) := by
  have atPoint (v : PTm n) : Γ ⊢[PRAAx] matEq
      (point codeRows p D (m+r) (sndT (borderCode L m r D v)))
      (blockDiagMat (point L p D m v) (identityMat r) m r) (m+r) (m+r) := by
    have eq := border_code_at (Γ := Γ) L p m r D v
    dsimp only at eq
    ipra_rw [borderCode_fst] at eq using [subst_matEq,subst_point]
    exact eq
  exact transport_border (valid_at hp vt) (atPoint t) (atPoint u)

theorem change_border_at (r u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (vt : Γ ⊢[PRAAx] validPoint L m D t) :
    let i := borderCode L m r D t
    let j := borderCode L m r D u
    Γ ⊢[PRAAx] matEq (changeAt codeRows p (m+r) (fstT i) (identityMat (m+r)) (sndT i) (sndT j))
      (blockDiagMat (changeAt L p m D (identityMat m) t u) (identityMat r) m r) (m+r) (m+r) := by
  dsimp only
  ipra_rw [borderCode_fst] using [subst_matEq,subst_changeAt]
  exact change_border_at_cutoff r u hp vt

#print axioms transport_border_of_matEq
#print axioms transport_border
#print axioms borderCode_fst
#print axioms change_border_at_cutoff
#print axioms change_border_at

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
