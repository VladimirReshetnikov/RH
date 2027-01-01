import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassIndicator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryMask
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassProjection

/-! # Reading an auxiliary class sum from the marked projection

Column a of the incidence matrix records whether the lift has label a.
Projecting that column and evaluating at the chosen translation gives
the rational coefficient of the auxiliary generator, up to the common
factor given by the group order. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 75000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteSum (sum)
open PrincipalSlots (groupSize groupRow liftBody markedWeight markedParameter)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_congr)
open RationalProjectedEnergy.Regular (classIndicator coefficientMask_sum)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {z : M.V} {b x h j a d : PTm 1}

theorem classMask_projected (L : PTm 1) (hx : dominatesAt M z x)
    (hh : lt h (rowCount b x) ∈ theory M z) (hs : lt (entry L j) (groupSize x) ∈ theory M z)
    (ha : lt a d ∈ theory M z) :
    (sum (classMask b x L h j a) (groupSize x) (var 0) ≐
      embed (multiply (natCode (groupSize x))
        (cell (projectedLift classIndicator b x h b d zero) (entry L j) a))) ∈ theory M z := by
  ipra_derive [p := hx.projected_lift_at hh hs ha classIndicator b zero]
  refine Prf.eqTrans ?_ (embed_congr (multiply_congr (.eqRefl _) p.eqSymm))
  have e := coefficientMask_sum (Γ := []) markedWeight (liftBody b x h b (groupRow x (entry L j)))
    (groupSize x) (inst1 markedParameter x) a (var 0 : PTm 1)
  simp only [inst1_var] at e
  exact e.weaken (List.nil_subset _)

theorem classMask_projected_at (L a : PTm 1) (hx : dominatesAt M z x)
    (hh : lt h (rowCount b x) ∈ theory M z) (hs : lt (entry L j) (groupSize x) ∈ theory M z) :
    (sum (classMask b x L h j a) (groupSize x) (var 0) ≐
      embed (multiply (natCode (groupSize x))
        (cell (projectedLift classIndicator b x h b (a+one) zero) (entry L j) a))) ∈ theory M z := by
  apply classMask_projected L hx hh hs
  ipra_derive []
  ipra_le!

#print axioms classMask_projected
#print axioms classMask_projected_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
