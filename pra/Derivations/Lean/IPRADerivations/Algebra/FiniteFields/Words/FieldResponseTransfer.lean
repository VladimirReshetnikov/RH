import IPRADerivations.Algebra.FiniteFields.Words.FieldResponseRows

/-! # Triangular transfer for a whole table of matrix responses

For each matrix A use the response v(A,x). The RHS sums the source
incidences over the whole matrix space. On the left each degree first
sums the target incidences over that same space, then applies its
coefficient. This allows a different input vector at every A. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle (size subst_size)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (integralEntry subst_integralEntry)
open LeanProofs.IPRA.Combinatorics.GaussianBinomialScaling (rowExponent)

variable {k : ℕ} {Γ : List (Fm PTm k)} {p f H z h μ b T i M : PTm k}

def responseTerm (v : PTm 2) (p f H z n h μ b T i j M P D c x : PTm k) :=
  iterateScale M P D c (monus i j) (signedLift M (integralEntry p (pw p f) μ b T n h i j))
    (residueVectorSumFold (targetProgram v) M D (size (pw p f) (n+h) n)
      (responseArgs p f H z n h j μ b T i M P D c x))

ipra_subst responseTerm [subst_iterateScale,subst_signedLift,subst_integralEntry,
  subst_residueVectorSumFold,subst_size,subst_responseArgs]

def responseBody (v : PTm 2) : PTm 2 :=
  imageRowProgram fun p f H z n h _ μ b T i j M P D c x =>
    responseTerm v p f H z n h μ b T i j M P D c x

theorem responseBody_at (v : PTm 2) (p f H z n h μ b T i j M P D c x : PTm k) :
    Γ ⊢[PRAAx] inst2 (responseBody v) j (responseArgs p f H z n h zero μ b T i M P D c x) ≐
      responseTerm v p f H z n h μ b T i j M P D c x := by
  unfold responseArgs imageActionArgs imageArgs
  ipra_eval [responseBody,imageRowProgram,subst_responseTerm]

theorem response_columns (v : PTm 2) (p f H z n h μ b T i P D c x : PTm k)
    (hM : Γ ⊢[PRAAx] le one M) :
    let data := responseArgs p f H z n h zero μ b T i M P D c x
    Γ ⊢[PRAAx] gridSum (colB (responseGrid v)) M D (succ i) (size (pw p f) (n+h) n) data ≐
      residueVectorSumFold (responseBody v) M D (succ i) data := by
  dsimp only
  unfold gridSum
  apply vector_fold_congr
  ipra_enter [_hj] with [hM] using [subst_gridData,subst_responseArgs,subst_size]
  exact (gridBody_at _ _ _ _ _ _).eqTrans
    ((response_column v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM).eqTrans
      (responseBody_at v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)

theorem response_transfer (v : PTm 2) (n P D c x : PTm k)
    (hf : Γ ⊢[PRAAx] valid p f H) (hz : Γ ⊢[PRAAx] z ≐ pw p b)
    (hq : Γ ⊢[PRAAx] pw p f ≐ z*z) (hh : Γ ⊢[PRAAx] h ≐ succ T)
    (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ) (hM : Γ ⊢[PRAAx] le one M) :
    let data := responseArgs p f H z n h zero μ b T i M P D c x
    Γ ⊢[PRAAx] residueVectorSumFold (responseBody v) M D (succ i) data ≐
      scalarVector M D (pw p μ)
        (residueVectorSumFold (sourceProgram v) M D (size (pw p f) (n+h) n) data) :=
  (response_columns v p f H z n h μ b T i P D c x hM).eqSymm.eqTrans
    ((vector_fubini (responseGrid v) _ _ _ _ _ hM).eqSymm.eqTrans
      (response_rows v n P D c x _ hf hz hq hh cover hM))

#print axioms responseBody_at
#print axioms response_columns
#print axioms response_transfer

end LeanProofs.IPRA.Algebra.FiniteFields
