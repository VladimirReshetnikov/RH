import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRowTests

/-! # Coefficients for the ordinary packet tests

The class and column indices select the response and support programs.
The marked group column is shared. It satisfies the coefficient test
for each class, selected column and embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open PrincipalSlots (first second width places groupSize markedWeight markedParameter)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed)
open RationalProjectedEnergy.Regular (scaledCoefficient)
open TerminalCoefficientColumn (packet packets packet_coefficients selected_coefficients target_at)
open TerminalGeneratorProjection (target)
open TerminalRestrictedMass (size)
open TerminalRestrictedMetric (coefficients)
open TerminalThetaPolynomial (group)

def markedPacket (x R S m : PTm 1) :=
  packet markedWeight R S m (groupSize x) (inst1 markedParameter x)

def markedPackets (x R S m c k r : PTm 1) :=
  packets markedWeight R S m (groupSize x) (inst1 markedParameter x) c k r

variable {M : PRAModel} {z : M.V} {x m i t h c k j r : PTm 1}

theorem marked_packet_at (R S : PTm 1)
    (ht : lt t (groupSize x) ∈ theory M z) (hi : lt i m ∈ theory M z) :
    (target (cell (group (markedPacket x R S m)) t zero) m i ≐
      embed (scaledCoefficient markedWeight (groupSize x) t (inst1 markedParameter x))) ∈
        theory M z := by
  ipra_derive [ht,hi]
  exact target_at markedWeight R S _ ht hi

theorem dominatesAt.marked_coefficients (hx : dominatesAt M z x) (R S : PTm 1)
    (hi : lt i m ∈ theory M z) :
    coefficients (markedPacket x R S m) m i (groupSize x) ∈ theory M z := by
  ipra_derive [bd := hx.principal_parameters.1,hp := hx.marked_kernel,hs := hx.marked_symmetric,hi]
  exact packet_coefficients R S (c := markedWeight) (w := inst1 markedParameter x)
    (q := inst1 first x) (p := inst1 second x) (d := inst1 width x) (f := inst1 places x)
    bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁ hp.andE₂ hs hi

theorem dominatesAt.packet_coefficients_at (hx : dominatesAt M z x) (R S : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h c ∈ theory M z)
    (hr : le r k ∈ theory M z) (hj : lt j r ∈ theory M z) :
    coefficients (cell (markedPackets x R S m c k r) h j) m i (groupSize x) ∈ theory M z := by
  ipra_derive [hh,hr,hj,b := hx.marked_coefficients (cell R h j) (cell S h j) hi]
  exact selected_coefficients markedWeight R S m i _ (inst1 markedParameter x) hh hr hj b

theorem dominatesAt.packet_rows (hx : dominatesAt M z x) (s : TerminalLiftPayload.Family)
    (R S F b N X B y v a W J D I H P Q : PTm 1)
    (hi : lt i m ∈ theory M z) (hr : le r k ∈ theory M z)
    (rows : ∀ j, lt j r ∈ theory M z → ∀ h, lt h c ∈ theory M z →
      let U := cell (markedPackets x R S m c k r) h j
      rationalLE (size U m i X) B ∈ theory M z ∧
        s.testsAt M z F U m i j h b N (groupSize x) X y v a W J D I H P Q) :
    s.rowTests M z F (markedPackets x R S m c k r) m i c b N (groupSize x) X r
      B y v a W J D I H P Q :=
  fun j hj h hh => ⟨hx.packet_coefficients_at R S hi hh hr hj,rows j hj h hh⟩

#print axioms marked_packet_at
#print axioms dominatesAt.marked_coefficients
#print axioms dominatesAt.packet_coefficients_at
#print axioms dominatesAt.packet_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
