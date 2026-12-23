import IPRADerivations.Algebra.FiniteFields.Words.FieldResponseGrid

/-! # The two orders of summation for a matrix response

Sum first over Hecke degrees to apply the incidence identity at each
matrix. In the other order, move the row coefficient and its repeated
right factor outside the sum over input matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (integralEntry subst_integralEntry)
open LeanProofs.IPRA.Combinatorics.GaussianBinomialScaling (rowExponent subst_rowExponent)

variable {k : ℕ} {Γ : List (Fm PTm k)}
variable {p f H z h μ b T i M : PTm k}

theorem response_row (v : PTm 2) (n A P D c x : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] pw p f ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] residueVectorSumFold (rowB (responseGrid v)) M D (succ i)
        (pairT A (responseArgs p f H z n h zero μ b T i M P D c x)) ≐
      scalarVector M D (pw p μ) (sourcePoint v p f H z n h i A M P D c x) := by
  refine Prf.eqTrans ?_ (incidence_action n A P D c (inst2 v A x) hf hz hq hh cover hM)
  unfold incidenceAction
  apply vector_fold_congr
  ipra_enter [_hj] using [subst_responseArgs,subst_imageActionArgs,subst_imageArgs,subst_inst2]
  exact (Fubini.row_pt _ _ _ _).eqTrans
    ((responseGrid_at v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      (incidenceBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)

theorem response_column (v : PTm 2) (p f H z n h μ b T i j P D c x N : PTm k)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] residueVectorSumFold (colB (responseGrid v)) M D N
        (pairT j (responseArgs p f H z n h zero μ b T i M P D c x)) ≐
      iterateScale M P D c (monus i j) (signedLift M (integralEntry p (pw p f) μ b T n h i j))
        (residueVectorSumFold (targetProgram v) M D N (responseArgs p f H z n h j μ b T i M P D c x)) := by
  apply iterateScale_fold _ _ _ _ _ _ _ _ _ _ _ hM
  ipra_enter [_hA] using [subst_responseArgs,subst_signedLift,subst_integralEntry]
  refine (Fubini.col_pt _ _ _ _).eqTrans ((responseGrid_at v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  unfold incidenceTerm iterateScale
  ipra_rw [targetProgram_at] using [subst_scalarVector,subst_residueIter]


theorem response_rows (v : PTm 2) (n P D c x N : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] pw p f ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ)
    (hM : Γ ⊢[PRAAx] le one M) :
    let data := responseArgs p f H z n h zero μ b T i M P D c x
    Γ ⊢[PRAAx] gridSum (rowB (responseGrid v)) M D N (succ i) data ≐
      scalarVector M D (pw p μ) (residueVectorSumFold (sourceProgram v) M D N data) := by
  dsimp only
  unfold gridSum
  apply scalar_fold _ _ _ _ _ _ _ _ hM
  ipra_enter [_hA] with [hf,hz,hq,hh,cover,hM] using
    [subst_gridData,subst_responseArgs,subst_valid,subst_rowExponent]
  ipra_rw [gridBody_at,sourceProgram_at] using [subst_scalarVector]
  exact response_row v _ _ _ _ _ _ hf hz hq hh cover hM

#print axioms response_row
#print axioms response_column
#print axioms response_rows

end LeanProofs.IPRA.Algebra.FiniteFields
