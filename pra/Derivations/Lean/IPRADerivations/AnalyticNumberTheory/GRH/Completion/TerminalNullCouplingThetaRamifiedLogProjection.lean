import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogSecond
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogShort
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedChiHistory
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedOuterLeading
import IPRADerivations.Algebra.FiniteSeries.RamifiedLogPair

/-! # Ramified logarithmic projection from one horizontal row

Only degrees above p see the leading pair of powers. For these
truncations the change of parameter turns the first signed
coefficient into the (p−1)-st derivative of the horizontal
coordinate. Compare that single derivative with 4A. -/

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedCurveRead (p d D R S a A : PTm n) :=
  let q := pw p (d+d)
  let I := pred p
  let H := curveHistory q D R S a (coeffZero q D) d
  lt p d ⟶ scalarVector p I one (inst2 readX I H) ≐ scalarVector p I two (scalarVector p I two A)
ipra_subst ramifiedCurveRead [subst_scalarVector,subst_inst2,subst_curveHistory,subst_coeffZero,pw]

theorem ramified_log_projection (p d D R S U V a E A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (pred p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : Γ ⊢[PRAAx] ramifiedCurveRead p d D R S a A) :
    let I := pred p
    let Y := dividedCurveParameter p d D I R S a
    Γ ⊢[PRAAx] projectJet p I (succ d) (ramifiedLogSeries p d D R S U V a E) ≐
      ramifiedHighProjection p I d A (projectJet p I (succ d) Y) := by
  intro I Y
  let q := pw p (d+d)
  let ρ := generatorPower q D R S I
  let W := projectedOmega q D I R S d a E
  let ω := ramifiedOmegaDigits q p D I R S V d W
  let χ := projectedChi q p D I R S d a E
  ipra_cases (lt_or_le p d) as [active,small] with [hp,h₃,hd,packet,dil,he,change,test]
  · have hq := packet.andE₂.andE₁
    have hI := packet.andE₂.andE₂.andE₂.andE₁
    have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
    have hD := le_trans Common.one_le_two dim.andE₁
    have hR := dim.andE₂.andE₁
    have live := le_of_lt active
    have row : (lt p d :: Γ) ⊢[PRAAx] lt I d := le_congr (Common.pos_of_two_le hp.andE₁) (.eqRefl _) live
    have coeff := ramified_chi_history p (d+d) D I R S U V d a E hp packet (.eqRefl _)
      (le_trans row (le_add_right d d)) (Common.lt_succ_of_le (le_of_lt row)) he change
    have initial := (ramified_digits_initial q p D I R S V d W hd hI).eqTrans
      (projected_omega_initial q D I R S d a E hq hD hR hd he)
    have hit := ramified_digits_exceptional q p D I R S U V d W packet row
    have cal := ramified_omega_calibration p d D R S U V a E hp live packet dil he change
    have pair := ramified_outer_leading p (d+d) D I R S U V ρ (entry χ I) (entry ω zero) (entry ω I)
      _ A hp h₃ (le_trans hd (le_add_right d d)) packet initial hit cal.andE₂ (coeff.eqTrans (test.impE active))
    have hom := packet_hom p q D I R S U V packet
    have off := ramified_outer_off p (d+d) D I R S U V (succ d) d Y χ ω hp h₃ packet
    exact jet_map_ramified_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hd hom
      ((project_body _ _ _).eqTrans pair.andE₁) ((project_body _ _ _).eqTrans pair.andE₂) off
  · exact project_ramified_outer_short p (d+d) D I R S U V d Y χ ω A hp h₃ packet small dil.andE₂.andE₁

#print axioms ramified_log_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
