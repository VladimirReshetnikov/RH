import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeResult
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedInitial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertQuadratic

/-! # The two powers of the formal parameter

Before halving, both branches have a scalar times a power of the
reduced formal parameter. Record the coefficient at degree two
and all higher degrees using the same unweighted input series. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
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
open ModularArithmetic (halfUnit subst_halfUnit odd_power)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def CurveBranch.firstDegree (s : CurveBranch) (p : PTm n) :=
  match s with
  | .inert => succ p
  | .ramified => two

def CurveBranch.parameterTerm (s : CurveBranch) (q D R S d C Y : PTm n) (p : PTm n) :=
  let M := succ d
  jetAct q D R S M C (match s with
    | .inert => jetPower q D R S M Y (succ p)
    | .ramified => jetMul q D R S M Y Y)

theorem CurveBranch.subst_firstDegree {m : ℕ} (σ : Fin n → PTm m) (s : CurveBranch) (p : PTm n) :
    Syn.subst σ (s.firstDegree p) = s.firstDegree (Syn.subst σ p) := by
  cases s <;> simp only [firstDegree,PTm.subst_succ,two,one,PTm.subst_zero]

theorem CurveBranch.subst_parameterTerm {m : ℕ} (σ : Fin n → PTm m) (s : CurveBranch)
    (q D R S d C Y p : PTm n) :
    Syn.subst σ (s.parameterTerm q D R S d C Y p) =
      s.parameterTerm (Syn.subst σ q) (Syn.subst σ D) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ d) (Syn.subst σ C) (Syn.subst σ Y) (Syn.subst σ p) := by
  cases s <;> simp only [parameterTerm,subst_jetAct,subst_jetPower,subst_jetMul,PTm.subst_succ]

theorem CurveBranch.subst_period {m : ℕ} (σ : Fin n → PTm m) (s : CurveBranch) (p : PTm n) :
    Syn.subst σ (s.period p) = s.period (Syn.subst σ p) := by
  cases s <;> simp only [period,pw,subst_ap2,two,one,PTm.subst_pred,PTm.subst_succ,PTm.subst_zero]

theorem CurveBranch.subst_guard {m : ℕ} (σ : Fin n → PTm m) (s : CurveBranch) (p : PTm n) :
    (s.guard p).subst σ = s.guard (Syn.subst σ p) := by
  cases s <;> simp only [guard,subst_le,Fm.subst_eq,rem,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero]

theorem CurveBranch.subst_reducedSeries {m : ℕ} (σ : Fin n → PTm m) (s : CurveBranch)
    (q D R S d C X : PTm n) :
    Syn.subst σ (s.reducedSeries q D R S d C X) =
      s.reducedSeries (Syn.subst σ q) (Syn.subst σ D) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ d) (Syn.subst σ C) (Syn.subst σ X) := by
  cases s <;> simp only [reducedSeries,subst_inertSeries,subst_ramifiedExponentSeries]

def CurveBranch.rawSeries (s : CurveBranch) (p I d C X : PTm n) :=
  s.parameterTerm p I zero zero d C (linearFrobeniusSeries p I zero zero d X s.step) p

theorem CurveBranch.subst_rawSeries {m : ℕ} (σ : Fin n → PTm m) (s : CurveBranch) (p I d C X : PTm n) :
    Syn.subst σ (s.rawSeries p I d C X) =
      s.rawSeries (Syn.subst σ p) (Syn.subst σ I) (Syn.subst σ d) (Syn.subst σ C) (Syn.subst σ X) := by
  cases s <;> simp only [rawSeries,subst_parameterTerm,subst_linearFrobeniusSeries,step,two,one,
    PTm.subst_succ,PTm.subst_zero]

theorem raw_series_high (s : CurveBranch) (p I d C X j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j (succ d)) (high : Γ ⊢[PRAAx] lt two j) :
    Γ ⊢[PRAAx] entry (s.reducedSeries p I zero zero d C X) j ≐ entry (s.rawSeries p I d C X) j := by
  cases s with
  | inert => exact .eqRefl _
  | ramified =>
    let W := CurveBranch.ramified.rawSeries p I d C X
    refine (half_prefix_at p I (succ d) W (succ two) j hj).eqTrans ?_
    ipra_rw [select_one _ _ _ (eqb_of_eq high)] using [subst_coeffScale]
    let Y := linearFrobeniusSeries p I zero zero d X one
    have row := jet_act_at p I zero zero (succ d) C (jetMul p I zero zero (succ d) Y Y) j hj
    exact (scalar_right_congr _ _ _ row).eqTrans ((one_product _ _ _ _ _ _ hp).eqTrans row.eqSymm)

theorem raw_series_two (p I d C X : PTm n) (hj : Γ ⊢[PRAAx] lt two (succ d)) :
    Γ ⊢[PRAAx] entry (CurveBranch.ramified.reducedSeries p I zero zero d C X) two ≐
      scalarVector p I (halfUnit p) (entry (CurveBranch.ramified.rawSeries p I d C X) two) := by
  let W := CurveBranch.ramified.rawSeries p I d C X
  refine (half_prefix_at p I (succ d) W (succ two) two hj).eqTrans ?_
  have early : Γ ⊢[PRAAx] lt two (succ two) := le_refl _
  ipra_rw [select_zero _ _ _ (eqb_zero_of_gt (Common.one_le_monus_of_lt _ _ early))]
    using [subst_coeffScale]

#print axioms CurveBranch.subst_firstDegree
#print axioms CurveBranch.subst_parameterTerm
#print axioms CurveBranch.subst_period
#print axioms CurveBranch.subst_guard
#print axioms CurveBranch.subst_reducedSeries
#print axioms CurveBranch.subst_rawSeries
#print axioms raw_series_high
#print axioms raw_series_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
