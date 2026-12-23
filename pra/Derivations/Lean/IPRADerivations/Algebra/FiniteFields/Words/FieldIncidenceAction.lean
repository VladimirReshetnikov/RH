import IPRADerivations.Algebra.FiniteFields.Words.FieldIncidenceSum
import IPRADerivations.Algebra.FiniteFields.Words.PackedImageAction

/-! # Triangular transfer on sums of individual incidence tests

At column j each retained image contributes the same weighted vector,
with j applications of the right factor. The row coefficient supplies
the other i−j applications. Both sides use the full ambient lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (integralEntry subst_integralEntry)
open LeanProofs.IPRA.Combinatorics.GaussianBinomialScaling (rowExponent)

variable {k : ℕ} {Γ : List (Fm PTm k)} {p f H z h μ b T i M : PTm k}

def incidenceTerm (p f H z n h A μ b T i j M P D c V : PTm k) :=
  scalarVector M D (signedLift M (integralEntry p (pw p f) μ b T n h i j))
    (residueIter M P D c (monus i j)
      (targetIncidence p f H z n h A j M D (residueIter M P D c j V)))

ipra_subst incidenceTerm [subst_scalarVector,subst_signedLift,subst_integralEntry,
  subst_residueIter,subst_targetIncidence]

def incidenceBody : PTm 2 := imageRowProgram incidenceTerm

def incidenceAction (p f H z n h A μ b T i M P D c V : PTm k) :=
  residueVectorSumFold incidenceBody M D (succ i)
    (imageActionArgs (imageArgs p f H z n h A μ b T i) M P D c V)

ipra_subst incidenceAction [subst_residueVectorSumFold,subst_imageActionArgs,subst_imageArgs]

theorem incidenceBody_at (p f H z n h A μ b T i j M P D c V : PTm k) :
    Γ ⊢[PRAAx] inst2 incidenceBody j (imageActionArgs (imageArgs p f H z n h A μ b T i) M P D c V) ≐
      incidenceTerm p f H z n h A μ b T i j M P D c V := by
  unfold imageActionArgs imageArgs
  ipra_eval [incidenceBody,imageRowProgram,subst_incidenceTerm]

theorem incidence_row (z n h A μ b T i P D c V : PTm k)
    (hf : Γ ⊢[PRAAx] valid p f H) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] appliesImageAction incidenceBody (imageActionArgs (imageArgs p f H z n h A μ b T i) M P D c V)
      p f H z n h A μ b T i M P D c V := by
  unfold appliesImageAction
  ipra_enter [_hj] with [hf,hM] using [subst_valid,subst_imageActionArgs,subst_imageArgs]
  refine (incidenceBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold incidenceTerm imageActionTerm
  ipra_rw [target_incidence _ _ _ _ _ _ _ hf hM] using [subst_scalarVector,subst_residueIter]

theorem incidence_action (n A P D c V : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] pw p f ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] incidenceAction p f H z n h A μ b T i M P D c V ≐
      scalarVector M D (pw p μ) (sourceIncidence p f H z n h A i M D (residueIter M P D c i V)) := by
  ipra_rw [source_incidence _ _ _ _ _ _ _ hf hM] using [subst_scalarVector]
  exact image_action_transfer hf hz hq hh cover hM (incidence_row _ _ _ _ _ _ _ _ _ _ _ _ hf hM)

#print axioms incidenceBody_at
#print axioms incidence_row
#print axioms incidence_action

end LeanProofs.IPRA.Algebra.FiniteFields
