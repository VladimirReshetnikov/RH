import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingSite

/-! Identify a single weighted contribution with the product on the original rows selected from the first Kronecker site, multiplied by the determinant of the change of directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData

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
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalSourceFamilyTable (horizon)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FrameData n)

def productData (u R i : PTm n) :=
  let H := rowOrder a.p u R i
  let f := a.family
  pairT (rowProductData a.p a.degree a.S H a.J (rowWeights a.p H u R f.size) f.drawings f.radix f.count)
    (a.determinant H)

def selectedProduct (H j : PTm n) :=
  let f := a.family
  let U := kroneckerRows a.p a.J f.radix a.degree f.rank (horizon f.shape) zero
  directionProduct a.p a.degree a.S H U (f.filling j)
    (markedSourceRows f.diagram f.marking f.fibres f.count j) f.count

def contribution (u R i l j : PTm n) :=
  let H := rowOrder a.p u R i
  let z := liftMul a.p a.degree a.S H (a.determinant H) (a.selectedProduct H j)
  rem (entry (rowWeights a.p H u R a.family.size) j * entry z l) (pw a.p (succ H))

theorem selected_product (H j : PTm n)
    (valid : Γ ⊢[PRAAx] a.family.valid) (hj : Γ ⊢[PRAAx] lt j a.family.size) :
    let f := a.family
    Γ ⊢[PRAAx] a.selectedProduct H j ≐ fillingProduct a.p a.degree a.S H a.J
      (entry f.drawings j) f.radix f.count :=
  marked_direction_product a.p a.degree a.S H a.J a.family.radix _ _ _ _ _ _ _ _ j
    valid (a.family.marking_valid valid) hj

theorem contribution_eq (u R i l j : PTm n)
    (valid : Γ ⊢[PRAAx] a.family.valid) (hj : Γ ⊢[PRAAx] lt j a.family.size) :
    let H := rowOrder a.p u R i
    Γ ⊢[PRAAx] weightedContribution changedWeight changedBody (pw a.p (succ H))
      (a.productData u R i) l j ≐ a.contribution u R i l j := by
  intro H
  refine congrAp2 remF (congrMul (changed_weight _ _ _ _ _ _ _ _ _ _ _) (entry_congr ?_ (.eqRefl l))) (.eqRefl _)
  exact (changed_body _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (product_congr _ _ _ (.eqRefl _) (a.selected_product H j valid hj).eqSymm)

#print axioms selected_product
#print axioms contribution_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData
