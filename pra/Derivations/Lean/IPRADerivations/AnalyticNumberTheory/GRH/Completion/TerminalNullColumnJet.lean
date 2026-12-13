import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnCost

/-! Use the actual product of the column determinants at Kronecker
radix one greater than the box count. The signed coefficients are the
real numerator coordinates of the filling polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalFillingPolynomialProduct (fillingHorizon)
open TerminalJetDivisibility (exponents coordinates homogeneous coordinates_homogeneous factorialTerms)
open TerminalJetExponential (rationalJet)

variable {Γ : List (Fm PTm 1)}

theorem slot_inst (t : PTm 1) : inst1 t (var 0) = t := by
  have e : (![var 0] : Fin 1 → PTm 1) = Syn.var := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [inst1,e,Syn.subst_id]

def slotTerms (N S V r : PTm 1) :=
  succ (fillingHorizon (slotFilling N S V r) (succ (traceHeightSum V r r)) r)

def slotJet (Q N S V r : PTm 1) (G : PTm 2) :=
  let d := traceHeightSum V r r
  let U := slotCount Q N
  rationalJet (factorialTerms (exponents d U) U) G
    (coordinates false (slotFilling N S V r) r d) (slotTerms N S V r) (var 0 : PTm 1)

theorem slot_homogeneous (Q N S V r : PTm 1) (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    let d := traceHeightSum V r r
    let U := slotCount Q N
    let F := slotFilling N S V r
    Γ ⊢[PRAAx] homogeneous (exponents d U) (coordinates false F r d) U
      (traceHeightSum F r r) (slotTerms N S V r) (var 0) := by
  intro d U F
  have labels := slot_labels Q N S V r layout
  have radix := le_congr (.eqRefl _) (slot_boxes (Γ := Γ) N S V r) (le_refl _)
  have h := coordinates_homogeneous (Γ := Γ) false F r d U (slotTerms N S V r) (var 0 : PTm 1)
    (by simpa only [slot_inst] using labels) (by simpa only [slot_inst] using radix)
  simpa only [slot_inst] using h

#print axioms slot_inst
#print axioms slot_homogeneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
