import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeWidth

/-! # The ramified slope tests from a single curve derivative

The packet, dilation and change of coordinate give the second
derivative identity. To identify the reduced series one further
comparison is needed when p < d. The quadratic term of the
logarithm is determined by the prescribed correction h = Xᴵ A. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedLogResult (p d D I R S V a h A : PTm n) :=
  let s := CurveBranch.ramified
  slopeTests p d D R S a h (s.period p) ⋏
    projectedTable slopeProgram p I d (correctionData p d D R S V a h (s.period p))
      (s.reducedSeries p I zero zero d (scalarVector p I two A) (unit (monicPacket p I zero zero)))
ipra_subst ramifiedLogResult [subst_slopeTests,subst_projectedTable,subst_correctionData,
  CurveBranch.subst_period,CurveBranch.subst_reducedSeries,subst_scalarVector,subst_unit,subst_monicPacket]

theorem ramified_curve_log (p d D R S U V a E h A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dim : Γ ⊢[PRAAx] D ≐ pred p * two)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (pred p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (hh : let q := pw p (d+d)
      Γ ⊢[PRAAx] h ≐ monicMul q D R S (generatorPower q D R S (pred p)) A)
    (test : Γ ⊢[PRAAx] ramifiedCurveRead p d D R S a A) :
    Γ ⊢[PRAAx] ramifiedLogResult p d D (pred p) R S V a h A := by
  let I := pred p
  let q := pw p (d+d)
  let Y := dividedCurveParameter p d D I R S a
  let Z := isogenyError q p D I R S V d Y (succ I)
  have h₃ := PhiLower.three_le_of_odd_prime hp odd
  have idx := Common.pos_of_two_le hp.andE₁
  have wide : Γ ⊢[PRAAx] le (p+one) D := by
    refine le_of_eq_add (d := monus p (succ two)) ?_
    ipra_rw [dim]
    ipra_lc natEq (eq_add_of_le h₃) - 2 * natEq idx
  have exp := idx.eqSymm.eqTrans (Common.pw_one p).eqSymm
  have lin := parameter_reduction p q D I R S U V d one Y Z hp packet (le_refl one)
    dil.andE₂.andE₁ (dil.andE₂.andE₂.eqTrans
      (jet_add_congr _ _ _ (jet_add_congr _ _ _ (.eqRefl _)
        (jet_power_congr _ _ _ _ _ (.eqRefl _) exp)) (.eqRefl _)))
  have second := ramified_curve_log_second p d D R S U V a E hp h₃ hd packet dim dil he change
  have read := ramified_log_projection p d D R S U V a E A hp h₃ hd packet dil he change test
  exact ramified_log_data_of_reduction p d D I R S U V a h A _ _ hp wide packet h₃ odd hh lin read second

#print axioms ramified_curve_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
