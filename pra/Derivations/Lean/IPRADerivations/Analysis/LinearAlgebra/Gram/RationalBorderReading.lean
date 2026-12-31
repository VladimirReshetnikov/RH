import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBorderIntertwining

/-! # Reading a matrix action after adjoining identity blocks -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (rectDiag subst_rectDiag)
open RationalKroneckerProduct (matKron_id_append)
open RationalMatrixAlgebra
open RationalMatrixValuation (intertwinesAt subst_intertwinesAt intertwines_rows intertwines_border)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem readRow_append (m r h L : PTm n) :
    Γ ⊢[PRAAx] matEq (readRow (m+r) h L)
      (rectDiag (readRow m h L) (readRow r h L) m r (m*h) (r*h)) (m+r) (m*h+r*h) := by
  have a := matKron_id_append (Γ := Γ) L m r one h
  ipra_rw* [Common.mul_one_right m,Common.mul_one_right r] at a using [subst_matEq,subst_rectDiag]
  exact a

theorem intertwines_readRow_border (r : PTm n) {p k L m h A B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (e : Γ ⊢[PRAAx] intertwinesAt p k (readRow m h L) A B m (m*h)) :
    Γ ⊢[PRAAx] intertwinesAt p k (readRow (m+r) h L)
      (blockDiagMat A (identityMat r) m r)
      (blockDiagMat B (identityMat (r*h)) (m*h) (r*h)) (m+r) ((m+r)*h) := by
  have dim : Γ ⊢[PRAAx] (m+r)*h ≐ m*h+r*h := by ipra_ring
  ipra_rw [dim] using [subst_intertwinesAt]
  exact intertwines_rows hp (readRow_append m r h L)
    (intertwines_border (readRow r h L) r (r*h) hp e)

#print axioms readRow_append
#print axioms intertwines_readRow_border

end LeanProofs.IPRA.Analysis.RationalSplitColumn
