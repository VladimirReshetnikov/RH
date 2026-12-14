import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedCurveLog
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedCoordinate

/-! # Supply the ramified coordinate from the scalar seed

The period I may be presented as a truncated difference. Only
the equality I = p−1 and the dimension 2I matter for the logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst isogenyError [subst_parameterJet,subst_jetAdd,subst_indeterminateJet,subst_jetPower]
ipra_subst curveDilation [pw,subst_curveParameter,subst_shiftRescale,MonicBasis.subst_basis,
  subst_dividedParameter,subst_jetDilation,subst_parameterEquation,subst_isogenyError]

theorem ramified_seed_log (p d D I R S U V a w h A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (period : Γ ⊢[PRAAx] I ≐ pred p) (dim : Γ ⊢[PRAAx] D ≐ I*two)
    (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a)
    (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (gen : Γ ⊢[PRAAx] primitiveResidue p (d+d) D R S (primeLift p (d+d) D R S w) (pred (pw p one)))
    (hh : let q := pw p (d+d)
      Γ ⊢[PRAAx] h ≐ monicMul q D R S (generatorPower q D R S I) A)
    (test : Γ ⊢[PRAAx] ramifiedCurveRead p d D R S a A) :
    Γ ⊢[PRAAx] ramifiedLogResult p d D I R S V a h A := by
  ipra_rw [period] at packet using [subst_parameterPacket]
  ipra_rw [period] at dil using [subst_curveDilation]
  ipra_rw [period] at hh using [subst_monicMul,subst_generatorPower]
  ipra_rw [period] using [subst_ramifiedLogResult]
  have e := ramified_coordinate_of_packet p d D R S U V a w hp packet hw gen
  exact ramified_curve_log p d D R S U V a _ h A hp odd hd packet
    (dim.eqTrans (congrMul period (.eqRefl _))) dil e.andE₁ e.andE₂ hh test

#print axioms ramified_seed_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
