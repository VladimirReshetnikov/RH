import IPRADerivations.Algebra.DividedPowers.PointUnit
import IPRADerivations.Algebra.DividedPowers.MarkedBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMarkedSeries

/-! # A marked comparison from identities of constant tables

All the tests use the output precision d + 1. The correction
difference is specified after doubling, so the input requires no
chosen representative for its half. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open Primes (prime)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_of_constant_eq (p k F R S d h H : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (eq :
      let b : TableContext Γ := ⟨pw p k,F,R,S,succ d,hq,hF,hR⟩
      constantTable b h = constantTable b H) :
    let b : TableContext Γ := ⟨pw p k,F,R,S,succ d,hq,hF,hR⟩
    let Q := quadraticSeries p k F R S d
    ofJet b (Q h) = ofJet b (Q H) := by
  intro b Q
  let q := pw p k
  let U := coeffUnit q F R S
  let M := coeffMul q F R S U
  have fix (v : PTm n) : ofJet b (Q v) = ofJet b (Q (M v)) := by
    refine (rescale_unit_class b (Q v)).symm.trans (of_jet_congr b ?_)
    refine (quadratic_rescale p k F R S d U v hq hF hR).eqTrans ?_
    unfold M Q U
    unfold q
    ipra_rw [coeff_unit_power (pw p k) F R S two hq hF hR] using [subst_quadraticSeries,subst_coeffMul]
  rw [fix h,fix H]
  apply of_jet_congr
  have read := unit_mul_of_constant_eq b (Common.one_le_succ d) eq
  unfold Q M
  ipra_rw [read] using [subst_quadraticSeries]

theorem marked_split_series_table (p k F R S d a A t r h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (change :
      let b : TableContext Γ := ⟨pw p k,F,R,S,succ d,hq,hF,hR⟩
      Marked.Change (constantTable b a) (constantTable b A) (constantTable b t) (constantTable b r))
    (balance :
      let b : TableContext Γ := ⟨pw p k,F,R,S,succ d,hq,hF,hR⟩
      2 * (constantTable b h - constantTable b r^2 * constantTable b H) =
        -(tableScalar b p * constantTable b t)) :
    let q := pw p k
    let b : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
    let j := ofJet b
    let T := splitSeries p k F R S d
    j (jetRescale q F R S (succ d) r (T A H))^2 =
      j (T a h)^2 * (1 + constant b t * j (translatedX p k F R S d a)) := by
  intro q b j T
  have short := restrict_marked_change b d (le_succ_self d) change
  obtain ⟨u,half,eq⟩ := marked_correction b p t r h H (ModularArithmetic.odd_power p k odd) balance
  let v := coeffAdd q F (coeffScale q F p u) (coeffMul q F R S (coeffPower q F R S r two) H)
  let Y := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
  have he : j (T a h) = j (T a v) :=
    congrArg (j Y * ·) (quadratic_of_constant_eq p k F R S d h v hq hF hR eq)
  rw [he]
  exact marked_split_series p k F R S d a A t r u v H hp hq hF hR short half (.eqRefl _)

theorem marked_curve_series_table (p k F R S X d a A t r h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (change :
      let b : TableContext Γ := ⟨pw p k,F,R,S,succ d,hq,hF,hR⟩
      Marked.Change (constantTable b a) (constantTable b A) (constantTable b t) (constantTable b r))
    (balance :
      let b : TableContext Γ := ⟨pw p k,F,R,S,succ d,hq,hF,hR⟩
      2 * (constantTable b h - constantTable b r^2 * constantTable b H) =
        -(tableScalar b p * constantTable b t)) :
    let q := pw p k
    let b : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
    let j := ofJet b
    let T := curveSeries p k F R S X d
    let D := jetRescale q F R S (succ d)
    j (D r (T A H))^2 =
      j (T a h)^2 * (1 + constant b t * j (D X (translatedX p k F R S d a))) := by
  intro q b j T D
  exact rescale_marked_square b r X (splitSeries p k F R S d A H) (splitSeries p k F R S d a h)
    t (translatedX p k F R S d a)
    (marked_split_series_table p k F R S d a A t r h H hp hq hF hR odd change balance)

#print axioms quadratic_of_constant_eq
#print axioms marked_split_series_table
#print axioms marked_curve_series_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
