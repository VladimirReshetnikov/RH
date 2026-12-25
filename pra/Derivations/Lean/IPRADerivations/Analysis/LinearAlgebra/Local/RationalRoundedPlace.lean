import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianRowTest

/-! # The two estimates needed for rounded places

The real and imaginary rows are obtained from the same basis and
scale. Rounding already provides both integrality certificates. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianL1 (norm1)
open RationalIntegerRounding (roundedRow rounded_integer)
open RationalRowEvaluation (evaluate defect)
open RationalStarAlgebraTraceForm (stdCol)

def OrderProgram.roundAt (p : OrderProgram) (Q R : PTm 1) :=
  roundedRow R p.basis p.d Q p.denom

structure RoundedPlaceTest (M : PRAModel) (x : M.V) (p : OrderProgram)
    (R W Q L Δ : PTm 1) : Prop where
  bound : ∀ j, lt j p.d ∈ theory M x →
    le (norm1 (evaluate (p.roundAt Q R) (p.roundAt Q W) p.d (stdCol p.d j))) L ∈ theory M x
  error : ∀ j k, lt j p.d ∈ theory M x → lt k p.d ∈ theory M x →
    le (norm1 (defect p.enlarged.E p.d Q (p.roundAt Q R) (p.roundAt Q W)
      (stdCol p.d j) (stdCol p.d k))) Δ ∈ theory M x

theorem RoundedPlaceTest.test {M : PRAModel} {x : M.V} {p : OrderProgram} {R W Q L Δ : PTm 1}
    (t : RoundedPlaceTest M x p R W Q L Δ) :
    GaussianRowTest M x p.enlarged (p.roundAt Q R) (p.roundAt Q W) Q L Δ := by
  refine ⟨?_,?_,t.bound,t.error⟩
  all_goals
    ipra_derive []
    exact rounded_integer _ _ _ _ _

#print axioms RoundedPlaceTest.test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
