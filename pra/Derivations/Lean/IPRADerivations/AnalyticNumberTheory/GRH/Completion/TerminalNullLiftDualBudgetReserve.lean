import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation
import IPRADerivations.Foundations.DivisionBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetRows

/-! Raise the degree-only allowance to the entire unused part of the shift for the given charge table. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianRationalHorner (qmul)
open SourceEvaluation (determinantSum fillings extent)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (coefficient)
open GaussianRationalHorner (qzero)
open ReplayLinear (network gridWidth localAgreement dualTest)
open RationalDeterminantPrimeIntegral (integral)
open LiftDual (dualMatrix flipMatrix subst_flipMatrix adjoint_flip pairing)
open ReplayLinear (commonOrder axis duality dualColumn multiplicity twist substitution)
open MinorSubst (degreeWord subst_degreeWord)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open VectorJet (rowVector)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem increase_scale (P R U b S V r J e f : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (h : le e f ∈ theory M x)
    (it : scaledRows a (theory M x) P R U b S V r J (pw a.p e) G) :
    scaledRows a (theory M x) P R U b S V r J (pw a.p f) G := by
  intro i hi live degree l hl
  have ctx := prepend hp (prepend h (prepend (it i hi live degree l hl)
    (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx
    (RationalPrimeDivisibility.integral_raise a.p e f _ (item ctx 0) (item ctx 1) (item ctx 2))

theorem reserve_degree (P R U b S V r J D I w f : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hd : le one D ∈ theory M x) (hf : le f w ∈ theory M x) :
    let d := traceHeightSum V r r
    scaledRows a (theory M x) P R U b S V r J (pw a.p (quo d D)) G →
    scaledRows a (theory M x) P R U b S V r J (pw a.p (monus (a.shift D I d w) f)) G := by
  intro d it
  have ctx := prepend hp (prepend hd (prepend hf (by simp [Uses] : Uses (theory M x) [])))
  have cap := close (maximal M x) ctx
    (Foundations.DivisionBounds.quo_le_scaled_remainder d D (pw a.p a.J) (I*a.cost) w f
      (item ctx 1) (pw_one_le (le_trans Common.one_le_two (item ctx 0).andE₁) a.J) (item ctx 2))
  exact increase_scale a P R U b S V r J _ _ G hp cap it

#print axioms increase_scale
#print axioms reserve_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
