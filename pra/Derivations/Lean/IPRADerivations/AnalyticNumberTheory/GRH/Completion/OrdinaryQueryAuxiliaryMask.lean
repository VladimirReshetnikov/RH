import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassIndicator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryCodes

/-! # Restricting the marked coefficients to a single translated class

Use the same class calculation as the address reader. The binary
program is fixed before varying the group index or the coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalHorner (qzero subst_qzero)
open PrincipalSlots (groupSize groupRow liftBody markedWeight markedParameter)
open RationalArithmetic (select subst_select select_one select_zero)
open RationalGaussianEmbedding (embed subst_embed)
open RationalProjectedEnergy.Regular (coefficientMask subst_scaledCoefficient)

variable {M : PRAModel} {z : M.V} {b x h j τ : PTm 1}

/-- Keep just the contributions landing at class a. -/
def classMask (b x L h j a : PTm 1) : PTm 2 :=
  let i := liftBody b x h b (groupRow x (entry L j))
  coefficientMask markedWeight i (groupSize x) (inst1 markedParameter x) a

theorem classMask_at (L a : PTm 1) (hx : dominatesAt M z x)
    (hh : lt h (rowCount b x) ∈ theory M z) (hs : lt (entry L j) (groupSize x) ∈ theory M z)
    (ht : lt τ (groupSize x) ∈ theory M z) :
    (inst2 (classMask b x L h j a) τ (var 0) ≐
      select (eqb (responseClass b x b L h j τ) a) qzero (markedScalar x τ)) ∈ theory M z := by
  let F := liftBody b x h b (groupRow x (entry L j))
  have e : inst2 (classMask b x L h j a) τ (var 0) =
      select (eqb (inst2 F τ (var 0)) a) qzero (markedScalar x τ) := by
    change Syn.subst ![τ,var 0] (classMask b x L h j a) = _
    simp only [classMask,coefficientMask,subst_select,subst_eqb,subst_qzero,subst_embed,subst_scaledCoefficient,
      subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
    rfl
  rw [e]
  ipra_derive [i := hx.lift_body_product hh ht hs b]
  unfold responseClass
  ipra_rw [i] using [subst_select,subst_eqb]

#print axioms classMask_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
