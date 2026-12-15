import IPRADerivations.Algebra.FiniteSeries.CoordinateMatrixRow
import IPRADerivations.Algebra.FiniteSeries.MatrixRowProgram

/-! # Products of a rational vector series evaluated on matrix rows

Use the same rational tensor, matrix and series at every precision.
The clearing base enters only in the comparison and can be different
from the residue prime. The number of rows and columns may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearedMatrix (p k m L r W M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    clearedRow (Syn.shift p) (Syn.shift k) (Syn.shift m) (Syn.shift L)
      (entry (Syn.shift W) (var 0)) (entry (Syn.shift M) (var 0)))
ipra_subst clearedMatrix [Syn.subst_shift,Syn.shift_subst,subst_clearedRow,subst_entry]

theorem cleared_matrix_at {p k m L r W M i : PTm n}
    (h : Γ ⊢[PRAAx] clearedMatrix p k m L r W M) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] clearedRow p k m L (entry W i) (entry M i) := by
  ipra_elim h at i with [hi] using [clearedMatrix,subst_clearedRow,subst_entry]

private def coordinateProductData (T m d L W X : PTm n) :=
  pairT (pairT (pairT T m) (pairT d L)) (pairT W X)
ipra_subst coordinateProductData

private def evaluatedRow : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  let Z := coordinateMatrixRow (fstT a) (sndT a) (fstT b) (sndT b) (entry (fstT c) (var 0))
  coordinateLinearEval (fstT a) (sndT a) (fstT b) (sndT b) Z (sndT c)

private theorem evaluated_row_at (T m d L W X i : PTm n) :
    Γ ⊢[PRAAx] inst2 evaluatedRow i (coordinateProductData T m d L W X) ≐
      coordinateLinearEval T m d L (coordinateMatrixRow T m d L (entry W i)) X := by
  ipra_eval [evaluatedRow,coordinateProductData,subst_coordinateLinearEval,subst_coordinateMatrixRow,subst_entry]

def coordinateMatrixProduct (T m d L r W X : PTm n) :=
  rationalWordFold evaluatedRow T m d L r (coordinateProductData T m d L W X)
ipra_subst coordinateMatrixProduct [subst_rationalWordFold,subst_coordinateProductData]

variable [Coefficients] [CoordinateCoefficients]

theorem cleared_matrix_product {p k b m R S T d L r W M X A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] lt R (pw (pw p k) m))
    (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hu : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m R S))
    (hz : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m zero zero))
    (hw : Γ ⊢[PRAAx] clearedMatrix p k m L r W M)
    (hx : Γ ⊢[PRAAx] clearedSeries p k b m d X A) :
    Γ ⊢[PRAAx] clearedWords p k b m d L (coordinateMatrixProduct T m d L r W X)
      (matrixProduct (pw p k) m R S d L r M A) := by
  unfold coordinateMatrixProduct matrixProduct formProduct
  refine cleared_word_fold _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ht hu ?_
  ipra_enter [hi] with [hp,hq,hm,hr,ht,hu,hz,hw,hx] using
    [subst_prime,subst_tensorModel,subst_clearedTable,subst_rationalBasis,subst_coeffUnit,
     subst_clearedMatrix,subst_clearedSeries,subst_coordinateProductData,subst_tripleData,subst_formData,pw]
  ipra_rw [evaluated_row_at,eval_form_body,matrix_row_at] using [subst_clearedWords,subst_evalJet]
  exact cleared_linear_eval hp hq hm hr ht hu (cleared_matrix_row hp ht hz (cleared_matrix_at hw hi))
    (network_form_homogeneous _ _ _ _ _ _ _ _) hx

#print axioms cleared_matrix_at
#print axioms cleared_matrix_product

end LeanProofs.IPRA.Algebra.FiniteSeries
