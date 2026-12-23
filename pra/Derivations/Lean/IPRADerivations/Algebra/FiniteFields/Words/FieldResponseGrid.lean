import IPRADerivations.Algebra.FiniteAlgebra.ResidueActionFold
import IPRADerivations.Algebra.FiniteFields.Words.FieldIncidenceAction

/-! # Response vectors indexed by field rectangles

Use one program for the response to each residue matrix. In the row
data, the slot that normally holds the input matrix holds the target
dimension instead. The summation index supplies the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (subst_residueVectorSumFold)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle (subst_size)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (subst_integralEntry)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def responseArgs (p f H z n h j μ b T i M P D c x : PTm k) :=
  imageActionArgs (imageArgs p f H z n h j μ b T i) M P D c x

ipra_subst responseArgs [subst_imageActionArgs,subst_imageArgs]

def sourcePoint (v : PTm 2) (p f H z n h i A M P D c x : PTm k) :=
  sourceIncidence p f H z n h A i M D (residueIter M P D c i (inst2 v A x))

def targetPoint (v : PTm 2) (p f H z n h j A M P D c x : PTm k) :=
  targetIncidence p f H z n h A j M D (residueIter M P D c j (inst2 v A x))

ipra_subst sourcePoint [subst_sourceIncidence,subst_residueIter,subst_inst2]
ipra_subst targetPoint [subst_targetIncidence,subst_residueIter,subst_inst2]

def sourceProgram (v : PTm 2) : PTm 2 :=
  imageRowProgram fun p f H z n h _ _ _ _ i A M P D c x => sourcePoint v p f H z n h i A M P D c x

def targetProgram (v : PTm 2) : PTm 2 :=
  imageRowProgram fun p f H z n h j _ _ _ _ A M P D c x => targetPoint v p f H z n h j A M P D c x

theorem sourceProgram_at (v : PTm 2) (p f H z n h j μ b T i A M P D c x : PTm k) :
    Γ ⊢[PRAAx] inst2 (sourceProgram v) A (responseArgs p f H z n h j μ b T i M P D c x) ≐
      sourcePoint v p f H z n h i A M P D c x := by
  unfold responseArgs imageActionArgs imageArgs
  ipra_eval [sourceProgram,imageRowProgram,subst_sourcePoint]

theorem targetProgram_at (v : PTm 2) (p f H z n h j μ b T i A M P D c x : PTm k) :
    Γ ⊢[PRAAx] inst2 (targetProgram v) A (responseArgs p f H z n h j μ b T i M P D c x) ≐
      targetPoint v p f H z n h j A M P D c x := by
  unfold responseArgs imageActionArgs imageArgs
  ipra_eval [targetProgram,imageRowProgram,subst_targetPoint]

def atMatrix (v : PTm 2) (p f H z n h μ b T i A M P D c x : PTm k) :=
  responseArgs p f H z n h A μ b T i M P D c (inst2 v A x)

ipra_subst atMatrix [subst_responseArgs,subst_inst2]

def matrixArgs (v : PTm 2) : PTm 2 :=
  imageRowProgram fun p f H z n h _ μ b T i A M P D c x => atMatrix v p f H z n h μ b T i A M P D c x

def responseGrid (v : PTm 2) : PTm 3 :=
  inst2 incidenceBody (var 1) (inst2 (matrixArgs v) (var 0) (var 2))

theorem matrixArgs_at (v : PTm 2) (p f H z n h μ b T i A M P D c x : PTm k) :
    Γ ⊢[PRAAx] inst2 (matrixArgs v) A (responseArgs p f H z n h zero μ b T i M P D c x) ≐
      responseArgs p f H z n h A μ b T i M P D c (inst2 v A x) := by
  unfold responseArgs imageActionArgs imageArgs
  ipra_eval [matrixArgs,imageRowProgram,subst_atMatrix]

theorem responseGrid_at (v : PTm 2) (p f H z n h μ b T i A j M P D c x : PTm k) :
    Γ ⊢[PRAAx] inst3 (responseGrid v) A j (responseArgs p f H z n h zero μ b T i M P D c x) ≐
      incidenceTerm p f H z n h A μ b T i j M P D c (inst2 v A x) := by
  simp only [inst3,responseGrid,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact (congrInst2 incidenceBody (.eqRefl j) (matrixArgs_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans
    (incidenceBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms sourceProgram_at
#print axioms targetProgram_at
#print axioms matrixArgs_at
#print axioms responseGrid_at

end LeanProofs.IPRA.Algebra.FiniteFields
