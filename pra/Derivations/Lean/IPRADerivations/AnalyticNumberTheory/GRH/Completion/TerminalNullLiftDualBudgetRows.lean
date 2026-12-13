import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualPaidTheory

/-! Pass from integral scaled pairings to vanishing of the scaled jet rows of the actual network. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

def scaledRows (Ω : Set (Fm PTm 1)) (P R U b S V r J c : PTm 1) (G : PTm 2) : Prop :=
  let d := traceHeightSum V r r
  let B := dualMatrix a P R U b d
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i (slotCount a.Q b)) (slotCount a.Q b) ≐ d) ∈ Ω →
    ∀ l : PTm 1, lt l a.degree ∈ Ω →
      integral a.p (multiply (natCode c) (pairing d U i G B J (var 0) l)) ∈ Ω

theorem scaled_row (g : Generated M x) (H P R U b S V r J c i : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (layout : slotLayout a.Q b S V r ∈ theory M x)
    (it : scaledRows a (theory M x) P R U b S V r J c G)
    (hi : lt i (slotTerms b S V r) ∈ theory M x) :
    let d := traceHeightSum V r r
    let N := slotCount a.Q b
    let T := jetFunctional d U G
    let K := commonOrder a.p d J T
    let B := substitution a P b d R U
    (coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ theory M x →
    (totalDegree (degreeCounts (succ d) i N) N ≐ d) ∈ theory M x →
    lt (pw (succ d) U * d * N) J ∈ theory M x →
    le (H + VectorGrid.depth (succ H + guardDigits a.p T J) J zero) P ∈ theory M x →
    (scalarVector (pw a.p K) a.degree c (scalarVector (pw a.p K) a.degree (multiplicity d N i)
      (rowVector a.p K a.degree T B J i)) ≐ sequence zero a.degree zero) ∈ theory M x := by
  intro d N T K B live degree wide enough
  have z := paid_column_zero g a.p a.degree d U i J c G (dualMatrix a P R U b d) hp
    (it i hi live degree)
  have nz : neg (coefficient (slotFilling b S V r) r d i ≐ qzero) ∈ theory M x := live
  have ctx := prepend hp (prepend layout (prepend nz (prepend degree (prepend wide (prepend enough
    (prepend z (by simp [Uses] : Uses (theory M x) [])))))))
  have radix := Blend.slot_radix a.Q b S V r i (item ctx 1) (item ctx 2)
  have word := MinorSubst.digit_word d N i radix.andE₁ radix.andE₂
  have hk := ReplayLinear.common_order_room a.p d U N i J H P T (item ctx 3) (item ctx 4) (item ctx 5)
  exact close (maximal M x) ctx
    (paid_identity a.p a.degree a.S P R d U N i J c G (item ctx 0) (a.positive (item ctx 0)) hk word (item ctx 6))

#print axioms scaled_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
