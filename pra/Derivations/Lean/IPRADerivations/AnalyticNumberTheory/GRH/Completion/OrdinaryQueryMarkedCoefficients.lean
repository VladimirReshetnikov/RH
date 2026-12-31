import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotFamilies

/-! # The marked coefficient on the two principal groups

The two marked tensor seeds determine the coefficient program and
its parameter before choosing a source or a test operator. The
coefficient data agree by reduction for every regular witness. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.ColumnFrames.PrimaryFamily (primaryCoefficient primaryArgument
  subst_primaryArgument primary_kernel)
open RationalIndependentColumns (idempotent)
open RationalProjectedEnergy.Regular (central centralKernel symmetric_of_central)
open RationalSymmetricFactorization (symmetric)
open SpreadRamifiedIndex (RegularWitness)

namespace PrincipalSlots

def markedWeight := primaryCoefficient

def markedParameter := primaryArgument first second width places

theorem marked_weight_eq (w : RegularWitness) :
    let a := markedProjection rankRequest w
    markedWeight = a.first.pairCoeff a.second ∧
      markedParameter = a.first.pairArg a.second a.span.N a.span.args :=
  ⟨rfl,rfl⟩

def groupArgs (x : PTm 1) :=
  args (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x)

def markedKernel (x : PTm 1) :=
  centralKernel markedWeight (groupSize x) (groupArgs x) (inst1 markedParameter x)

theorem marked_parameter_at (x : PTm 1) :
    inst1 markedParameter x =
      primaryArgument (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x) := by
  simp only [inst1,markedParameter,subst_primaryArgument]

end PrincipalSlots

open PrincipalSlots (markedWeight markedParameter markedKernel marked_parameter_at groupArgs
  groupSize width places)

variable {M : PRAModel} {z : M.V} {x : PTm 1}

theorem dominatesAt.marked_kernel (hi : dominatesAt M z x) :
    (central markedWeight (groupSize x) (groupArgs x) (inst1 markedParameter x) ⋏
      idempotent (markedKernel x) (groupSize x)) ∈ theory M z := by
  rw [markedKernel,marked_parameter_at]
  ipra_derive [bd := hi.principal_parameters.1]
  exact primary_kernel (inst1 width x) (inst1 places x) bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁

theorem dominatesAt.marked_symmetric (hi : dominatesAt M z x) :
    symmetric (markedKernel x) (groupSize x) ∈ theory M z := by
  ipra_derive [bd := hi.principal_parameters.1,k := hi.marked_kernel]
  exact symmetric_of_central (d := inst1 width x) (f := inst1 places x)
    bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁ k.andE₁ k.andE₂

#print axioms PrincipalSlots.marked_weight_eq
#print axioms PrincipalSlots.marked_parameter_at
#print axioms dominatesAt.marked_kernel
#print axioms dominatesAt.marked_symmetric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
