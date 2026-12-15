import IPRADerivations.Algebra.DividedPowers.ProjectedLogRows
import IPRADerivations.Algebra.DividedPowers.FilteredLogProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertLogSecond
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeWidth

/-! # The inert slope tests and projected correction from curve data

Use the same input test and coordinate change as in the dilation
argument. No lower bound on the truncation beyond positivity and
no invertibility assumption on the leading coefficient are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared
  (projectedLogCoefficient subst_projectedLogCoefficient projectedLogSecond
    subst_projectedLogSecond projected_log_row_second)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalJetExponential (inertDegree inert_square subst_inertDegree)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inertLogCoefficient (p d R S U a E : PTm n) :=
  projectedLogCoefficient p d (inertDegree p) R S U a E
ipra_subst inertLogCoefficient [subst_inertDegree,subst_projectedLogCoefficient]

def inertLogResult (p d R S V a h L : PTm n) :=
  let D := inertDegree p
  let s := CurveBranch.inert
  slopeTests p d D R S a h (s.period p) ⋏
    projectedTable slopeProgram p D d (correctionData p d D R S V a h (s.period p))
      (s.reducedSeries p D zero zero d (scalarVector p D one L) (unit (monicPacket p D zero zero)))
ipra_subst inertLogResult [subst_inertDegree,subst_slopeTests,subst_projectedTable,subst_correctionData,
  CurveBranch.subst_period,CurveBranch.subst_reducedSeries,HeckeColengthResidueSums.subst_scalarVector,
  subst_unit,subst_monicPacket]

theorem inert_log_projection (p d R S U V a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : let D := inertDegree p
      Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D D R S U V)
    (dil : let D := inertDegree p
      Γ ⊢[PRAAx] curveDilation p d D D R S V a) :
    let D := inertDegree p
    let L := inertLogCoefficient p d R S U a E
    Γ ⊢[PRAAx] projectJet p D (succ d) (inertLogSeries p d R S U a E) ≐
      CurveBranch.inert.rawSeries p D d (scalarVector p D one L) (unit (monicPacket p D zero zero)) := by
  intro D L
  let q := pw p (d+d)
  let Y := dividedCurveParameter p d D D R S a
  let T := isogenyError q p D D R S V d Y (succ D)
  have exp := (inert_square p hp).eqTrans (Common.pw_two p).eqSymm
  have eq : Γ ⊢[PRAAx] parameterEquation q D D R S d Y T (pw p two) :=
    .andI dil.andE₂.andE₁ (dil.andE₂.andE₂.eqTrans
      (jet_add_congr _ _ _ (jet_add_congr _ _ _ (.eqRefl _)
        (jet_power_congr _ _ _ _ _ (.eqRefl _) exp)) (.eqRefl _)))
  exact project_log_outer_raw p (d+d) D D R S U V d Y T (projectedChi q p D D R S d a E)
    (omegaDigits p D D d (projectedOmega q D D R S d a E)) hp packet eq

theorem inert_log_data (p d R S U V a h C E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : let D := inertDegree p
      Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D D R S U V)
    (dil : let D := inertDegree p
      Γ ⊢[PRAAx] curveDilation p d D D R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) (inertDegree p) (succ d) E two)
    (change : let q := pw p (d+d)
      let D := inertDegree p
      Γ ⊢[PRAAx] curveParameter p (d+d) D D R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : let D := inertDegree p
      Γ ⊢[PRAAx] curveInputTest p d D D R S a C) :
    Γ ⊢[PRAAx] inertLogResult p d R S V a h (inertLogCoefficient p d R S U a E) := by
  let D := inertDegree p
  have second := inert_log_second p d R S U V a C E hp h₃ hd packet dil he change test
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hq := packet.andE₂.andE₁
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have rows : Γ ⊢[PRAAx] logRows (pw p (d+d)) p D R S
      (slopeData p (d+d) D R S d a h) d (inertLogSeries p d R S U a E) := by
    dsimp only [D]
    unfold logRows
    ipra_enter [hj,high] with [hp,hq,hD,hR,second] using [subst_prime,pw,subst_slopeData,
      subst_projectedLogSecond,MonicBasis.subst_basis,subst_inertDegree,subst_inertLogSeries]
    exact projected_log_row_second _ _ _ _ _ _ _ _ _ _ _ hp hq hD hR hj high second
  exact log_data p d D D R S U V a h _ _ _ hp (inert_width p hp) packet h₃
    (inert_log_projection p d R S U V a E hp packet dil) rows

#print axioms inert_log_projection
#print axioms inert_log_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
