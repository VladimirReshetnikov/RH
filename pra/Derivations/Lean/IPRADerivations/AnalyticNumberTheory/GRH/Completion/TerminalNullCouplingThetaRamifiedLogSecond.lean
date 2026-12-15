import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedDifferential
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogRowsSecond
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDilation
import IPRADerivations.Algebra.FiniteSeries.CongruencePeriod
import IPRADerivations.Algebra.DividedPowers.OrdinaryRamifiedLog
import IPRADerivations.Algebra.DividedPowers.EvaluatedDifferentials

/-! # The ramified double primitive satisfies the full curve equation

Both input series live on the same degree lattice. The inverse
velocity digit comes from the change of parameter itself, so the
quadratic correction is absent from this identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (evaluated_omega_mul evaluated_chi_mul)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedLogSeries (p d D R S U V a E : PTm n) :=
  let q := pw p (d+d)
  let I := pred p
  let Y := dividedCurveParameter p d D I R S a
  let χ := projectedChi q p D I R S d a E
  let W := projectedOmega q D I R S d a E
  let ω := ramifiedOmegaDigits q p D I R S V d W
  ramifiedOuterSum p (d+d) D R S (succ d) d (generatorPower q D R S I) U V Y χ ω
ipra_subst ramifiedLogSeries [subst_ramifiedOuterSum,subst_generatorPower,subst_dividedCurveParameter,
  subst_projectedChi,subst_ramifiedOmegaDigits,subst_projectedOmega,pw]

theorem ramified_curve_log_second (p d D R S U V a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dim : Γ ⊢[PRAAx] D ≐ pred p * two)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (pred p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E)) :
    Γ ⊢[PRAAx] ramifiedLogSecondEquation p (d+d) D R S d a (ramifiedLogSeries p d D R S U V a E) := by
  let q := pw p (d+d)
  let I := pred p
  let X := MonicBasis.basis q D one
  let J := dilatedCurveParameter p d D I R S a
  let XJ := jetAct q D R S (succ d) X J
  let W := projectedOmega q D I R S d a E
  let χ := projectedChi q p D I R S d a E
  let B := evalJet q D R S d (succ d) XJ (projectedVelocity q D I R S d a E)
  let G := jetRescale q D R S (succ d) X
    (congruencePart q D (succ d) (pred (pw p one)) I (translatedX p (d+d) D R S d a))
  have hh := le_trans hd (le_add_right d d)
  have law := ramified_digits_law p d D R S U V a E hp packet dim dil he change
  have root := packet_quadratic_generator _ _ _ _ _ _ _ _ packet dim
  have period : Γ ⊢[PRAAx] I ≐ pred (pw p one) := congrPred (Common.pw_one p).eqSymm
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,hq,_,hI,_,dimD,hR,_,_,unit⟩
  have hD := le_trans Common.one_le_two dimD
  have sw := projected_omega_support q D I R S d a E hq hD hR hI
  have sc := ramified_chi_support q p D I R S d a E hq hD hR hI (.eqRefl _)
  have low := dilated_parameter_vanish p d D I R S V a dil
  have van : Γ ⊢[PRAAx] jetVanish q D (succ d) XJ one := jet_vanish_act _ _ _ _ _ _ _ _ low
  have speed := dilated_parameter_euler p d D I R S V a E hp hd hD hR hI dil he change
  have inv := evaluated_omega_mul q D I R S d a E XJ hq hD hR hd he van
  have prod := evaluated_chi_mul q p D I R S d a E XJ hq hD hR hd he van
  have part := dilated_parameter_x_part p d D I R S V a E I hp hd hD hR hI dil he change
  refine DividedPowers.OrdinaryRing.ramified_log_second p (d+d) D R S d X (generatorPower q D R S I)
    U V (dividedCurveParameter p d D I R S a) W (ramifiedOmegaDigits q p D I R S V d W) χ B G
    hp h₃ hh hD hR root (.eqRefl _) unit hI low law sw sc speed inv ?_
  exact prod.eqTrans (jet_scale_congr _ _ _ (.eqRefl _) (part.eqTrans
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _) (congruence_part_period _ _ _ _ _ period))))

#print axioms ramified_curve_log_second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
