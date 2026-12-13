import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointTargets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedDivisor

/-! Use exact joint traces directly at the original determinant.
Their local integrality both pays the cofactor test and supplies
the unit-column probes without estimating any mixed sum. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize positive_form)
open RationalArgmin (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeJoint (targets charged_target subst_targets)
open TerminalTraceRecovery (hankel)
open TerminalLatticeDescent (probes sample subst_sample subst_loss)
open TerminalLatticeChart (firstIntegral subst_firstIntegral)
open TerminalLocalCoefficient (transfer)

def localTargets (p c T F G m L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ localRow (Syn.shift p) (Syn.shift c)
    (targets (Syn.shift T) (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift L))
    (Syn.shift m) (var 0))

ipra_subst localTargets [Syn.subst_shift,Syn.shift_subst]

theorem target_divides (c T F G m L j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] dividesRow c (orbit (action c F G m) m j) (targets T F G m L) m j := by
  unfold dividesRow
  ipra_enter [hi] with [hj]
  exact dvd_congr_left (congrSucc (congrSnd (charged_target _ _ _ _ _ _ _ _ hi hj).eqSymm))
    (spacing_dvd _ _ _ _ hi)

theorem arithmetic_of_targets (p c T F G m L j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] localTargets p c T F G m L) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] arithmeticRow m (targets T F G m L) j (factorAt p c F G m j) := by
  ipra_specialize ht at j as h with [hj] using [localTargets]
  exact arithmetic_row _ _ _ _ _ _ _ hp h (target_divides _ _ _ _ _ _ _ hj)

theorem first_of_targets (p c T F G m L j : PTm n)
    (h : Γ ⊢[PRAAx] localRow p c (targets T F G m L) m j)
    (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] firstIntegral p (sample (hankel T m) (action c F G m) m j) m := by
  unfold firstIntegral
  ipra_enter [hi] with [hj,h] using [subst_sample,RationalDeterminantPrimeIntegral.subst_integral]
  ipra_scope i sh Δ
  ipra_specialize h at i as t with [hi] using [localRow,RationalDeterminantPrimeIntegral.subst_integral]
  exact transfer _ (charged_target _ _ _ _ _ _ _ _ hi hj).eqSymm t

theorem probes_of_targets (p c T F G m : PTm n)
    (h : Γ ⊢[PRAAx] localTargets p c T F G m (cut p (hankel T m) m)) :
    Γ ⊢[PRAAx] probes p (hankel T m) (action c F G m) m := by
  unfold probes
  ipra_enter [hj] with [h] using [subst_loss,subst_firstIntegral,subst_sample]
  ipra_scope j sh Δ
  ipra_specialize h at j as t with [hj] using [localTargets]
  exact first_of_targets _ _ _ _ _ _ _ _ t hj

#print axioms arithmetic_of_targets
#print axioms probes_of_targets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
