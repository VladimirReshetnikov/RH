import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarIteration
import IPRADerivations.Algebra.FiniteAlgebra.SignedResidueSum
import IPRADerivations.Algebra.FiniteFields.Words.FieldImageTransfer

/-! # A triangular row acting on residue vectors

The input at column j already contains j applications of the common
factor. The coefficient supplies the remaining i−j applications.
This contracts a row in any layout at any positive residue modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold (residueVectorSumFold)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_multiply)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (integralEntry subst_integralEntry)
open LeanProofs.IPRA.Combinatorics.GaussianBinomialScaling (rowExponent)

variable {k : ℕ} {Γ : List (Fm PTm k)}
variable {p f H z n h A μ b T i j M P D c V x : PTm k} {g : PTm 2}

def imageActionTerm (p f H z n h A μ b T i j M P D c V : PTm k) :=
  scalarVector M D (signedLift M (integralEntry p (pw p f) μ b T n h i j))
    (residueIter M P D c (monus i j)
      (scalarVector M D (targetImages p f H z n h A j) (residueIter M P D c j V)))

ipra_subst imageActionTerm [subst_scalarVector,subst_signedLift,subst_integralEntry,
  subst_residueIter,subst_targetImages]

def appliesImageAction (g : PTm 2) (x p f H z n h A μ b T i M P D c V : PTm k) :=
  let s := fun v : PTm k => Syn.shift v
  Fm.all (lt (var 0) (succ (s i)) ⟶ inst2 g (var 0) (s x) ≐
    imageActionTerm (s p) (s f) (s H) (s z) (s n) (s h) (s A) (s μ) (s b) (s T) (s i)
      (var 0) (s M) (s P) (s D) (s c) (s V))

ipra_subst appliesImageAction [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_imageActionTerm]

theorem image_action_term (hM : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] imageActionTerm p f H z n h A μ b T i j M P D c V ≐
      scalarVector M D (signedLift M (imageBody.val j (imageArgs p f H z n h A μ b T i)))
        (residueIter M P D c i V) := by
  refine Prf.eqTrans ?_ (signed_scalar_vector M D _ hM (imageBody_at p f H z n h A μ b T i j)).eqSymm
  unfold imageActionTerm imageTerm
  ipra_rw [residue_iter_scale_split _ _ _ _ _ _ hM hj,
    signedLift_scale M (integralEntry p (pw p f) μ b T n h i j) (targetImages p f H z n h A j)]
    using [subst_scalarVector]
  exact scalar_vector_multiply _ _ _ _ _ hM

/-- The entire row acts by one signed coefficient on the common iterate. -/
theorem image_action_contract (hM : Γ ⊢[PRAAx] le one M)
    (row : Γ ⊢[PRAAx] appliesImageAction g x p f H z n h A μ b T i M P D c V) :
    Γ ⊢[PRAAx] residueVectorSumFold g M D (succ i) x ≐
      scalarVector M D (signedLift M (imageSum p f H z n h A μ b T i)) (residueIter M P D c i V) := by
  refine signed_residue_sum imageBody g M D (residueIter M P D c i V) (succ i)
    (imageArgs p f H z n h A μ b T i) x hM ?_
  unfold appliesImageAction at row
  ipra_enter [hj] with [hM] using [subst_imageArgs,subst_residueIter]
  exact (row.allOpen.wk.impE hj).eqTrans (image_action_term hM (Order.le_of_lt_succ hj))

theorem image_action_transfer (hf : Γ ⊢[PRAAx] valid p f H)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] pw p f ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ)
    (hM : Γ ⊢[PRAAx] le one M)
    (row : Γ ⊢[PRAAx] appliesImageAction g x p f H z n h A μ b T i M P D c V) :
    Γ ⊢[PRAAx] residueVectorSumFold g M D (succ i) x ≐
      scalarVector M D (pw p μ)
        (scalarVector M D (sourceImages p f H z n h A i) (residueIter M P D c i V)) := by
  refine (image_action_contract hM row).eqTrans ?_
  refine (signed_scalar_vector M D _ hM (image_transfer n A hf hz hq hh cover)).eqTrans ?_
  ipra_rw [signedLift_ofNat] using [subst_scalarVector]
  exact (scalar_vector_multiply _ _ _ _ _ hM).eqSymm

#print axioms image_action_term
#print axioms image_action_contract
#print axioms image_action_transfer

end LeanProofs.IPRA.Algebra.FiniteFields
