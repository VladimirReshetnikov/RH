import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveResidueEquation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # Scalar tests on the reduction of the original curve action

Use a scalar b in the residue algebra. Its lift into the source
coefficient algebra projects to the same scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open MonicProjection (low_binomial lowZero)
open ModularArithmetic (base_divides_power)
open BinomialReduction (relation_lt)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarCurveData (p k D I R S d a P b E f : PTm n) :=
  let q := pw p k
  let z := translatedCoordinate p k D R S d a
  let ev := evalJet q D R S d (succ d) z
  let reduced := projectJet p I (succ d) f
  jetVanish q D (succ d) E two ⋏
    curveParameter p k D I R S d a ≐ ev (coordinateGenerator q D R S d E) ⋏
    jetRescale q D R S (succ d) P z ≐ ev f ⋏
    (lt (succ I) (succ d) ⟶ jetVanish p I (succ d) reduced (succ I) ⋏
      entry reduced (succ I) ≐ actionScalar p I zero zero b)

theorem project_action_scalar (q p D I R S U V b : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    Γ ⊢[PRAAx] scalarVector p I one (actionScalar q D R S b) ≐ actionScalar p I zero zero b := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,_,hR,_,_,_⟩
  refine (project_scale _ _ _ _ _ _ (le_trans Common.one_le_two hp) (le_trans Common.one_le_two hq)
    div hi).eqTrans ?_
  exact scalar_right_congr _ _ _ (project_unit _ _ _ _ _ _ _ hp hq lo hi hR)

theorem scalar_curve_equation (p d D I R S U V a P J b E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (signed : let q := pw p (d+d)
      Γ ⊢[PRAAx] signedAction q p D I R S U V P J (actionScalar q D R S b))
    (data : Γ ⊢[PRAAx] scalarCurveData p (d+d) D I R S d a P b E f) :
    Γ ⊢[PRAAx] curveDilation p d D I R S V a := by
  have scalar := project_action_scalar _ _ _ _ _ _ _ _ b signed.andE₁
  unfold scalarCurveData at data
  ipra_rcases data as ⟨he,change,act,row⟩
  refine curve_residue_equation _ _ _ _ _ _ _ _ _ _ _ _ E f hp hd signed ?_
  refine .andI he (.andI change (.andI act (.impI ?_)))
  have hi : lt (succ I) (succ d) :: Γ ⊢[PRAAx] lt (succ I) (succ d) := .hyp0
  have h := row.wk.impE hi
  exact .andI h.andE₁ ((project_jet_at _ _ _ _ _ .hyp0).eqSymm.eqTrans (h.andE₂.eqTrans scalar.wk.eqSymm))

#print axioms project_action_scalar
#print axioms scalar_curve_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
