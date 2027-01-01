import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianLevelScalarInterpolation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchClearing

/-! # Recovering the normalized branch from a sample of a square root of −1

The sign at a generator sample selects a branch of the two-square
factorization. Its scalar inherits the precision of the square test. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.IntervalBranch (subst_below)
open GaussianImaginaryBranch (choice choice_zero choice_one flag flag_bit interpolate subst_choice)
open GaussianLevelScalar (interpolate_scalar subst_scalar)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalReciprocal (qone)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t I : PTm 1) {w ε η : PTm 1}

theorem branchScalar_congr (h : Γ ⊢[PRAAx] ε ≐ η) :
    Γ ⊢[PRAAx] branchScalar s x t I ε ≐ branchScalar s x t I η := by
  dsimp only [branchScalar,primeFactor]
  ipra_rw [h] using [subst_scalar,subst_below]

theorem branch_choice (J : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I) :
    Γ ⊢[PRAAx] choice (flag J) (branchScalar s x t I zero) ≐ branchScalar s x t I (flag J) := by
  have c := branchScalar_conjugate s x t I orig cert
  ipra_cases flag_bit J as [a,b] with [c]
  · refine Prf.eqTrans ?_ (branchScalar_congr s x t I a.eqSymm)
    ipra_rw [a] using [subst_choice]
    exact choice_zero _
  · refine Prf.eqTrans ?_ (branchScalar_congr s x t I b.eqSymm)
    ipra_rw [b] using [subst_choice]
    exact (choice_one _).eqTrans c

theorem branch_interpolation {J A B : PTm 1}
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I)
    (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul J J) (qnegative qone) A B) :
    Γ ⊢[PRAAx] distanceBounded (interpolate (branchScalar s x t I zero) J)
      (branchScalar s x t I (flag J)) A B := by
  have hn := le_trans Common.one_le_two (prime_of_test cert.andE₂.andE₂.andE₁).andE₁
  refine distance_congr (.eqRefl _) (branch_choice s x t I J orig cert) (.eqRefl _) (.eqRefl _) ?_
  exact interpolate_scalar (primeFactor_norm s x t I zero orig cert) hn (pw_one_le hn _)
    (level_power_degree_even s x t I srcF srcG six large) hB h

#print axioms branchScalar_congr
#print axioms branch_choice
#print axioms branch_interpolation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
