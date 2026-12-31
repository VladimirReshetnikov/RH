import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCoefficientMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientSupport

/-! # The row conditions with one common translation list

For a fixed embedding, supply one bound on the translation weights.
Only the response tests still carry both a class and a column index. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table)
open PrincipalSlots (groupSize markedWeight markedParameter)
open RationalArgmin (rationalLE rationalLE_congr)
open TerminalCoefficientColumn (supportMass shared_mass)
open TerminalRestrictedMass (size)

variable {M : PRAModel} {z : M.V} {x m i h c k j r : PTm 1}

def sharedPackets (x R S m c k r : PTm 1) :=
  markedPackets x R (table (var 2) c k S) m c k r

theorem shared_packet_mass (x R S m i X : PTm 1)
    (hh : lt h c ∈ theory M z) (hr : le r k ∈ theory M z) (hj : lt j r ∈ theory M z) :
    (size (cell (sharedPackets x R S m c k r) h j) m i X ≐ supportMass S m i X) ∈ theory M z := by
  ipra_derive [hh,hr,hj]
  exact shared_mass markedWeight R S m i (groupSize x) (inst1 markedParameter x) X hh hr hj

theorem dominatesAt.shared_rows (hx : dominatesAt M z x) (s : TerminalLiftPayload.Family)
    (R S F b N X B y v a W J D I H P Q : PTm 1)
    (hi : lt i m ∈ theory M z) (hr : le r k ∈ theory M z)
    (bound : rationalLE (supportMass S m i X) B ∈ theory M z)
    (tests : ∀ j, lt j r ∈ theory M z → ∀ h, lt h c ∈ theory M z →
      let U := cell (sharedPackets x R S m c k r) h j
      s.testsAt M z F U m i j h b N (groupSize x) X y v a W J D I H P Q) :
    s.rowTests M z F (sharedPackets x R S m c k r) m i c b N (groupSize x) X r
      B y v a W J D I H P Q := by
  refine hx.packet_rows s R (table (var 2) c k S) F b N X B y v a W J D I H P Q hi hr ?_
  intro j hj h hh
  refine ⟨?_,tests j hj h hh⟩
  ipra_derive [e := shared_packet_mass x R S m i X hh hr hj,bound]
  exact rationalLE_congr e.eqSymm (.eqRefl _) bound

#print axioms shared_packet_mass
#print axioms dominatesAt.shared_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
