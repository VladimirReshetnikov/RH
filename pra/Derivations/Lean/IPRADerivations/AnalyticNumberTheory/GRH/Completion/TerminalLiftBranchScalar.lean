import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianLevelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchParity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelGaussian
import IPRADerivations.Foundations.IntervalBranch

/-! # Exact Gaussian scalar for the selected prime

Use the two-square witnesses of the selected prime. Each choice
of the sign of its imaginary part gives a rational scalar with
the exact squared modulus. Identifying the sign in each embedding
is a separate step. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (Aw Bw)
open LeanProofs.IPRA.Foundations.IntervalBranch (below of_lt of_le)
open ComplexLogarithmRemainder (code normSq subst_normSq)
open GaussianFieldTactics (normSq_code_ofNat normSq_code_neg_im)
open GaussianLevelScalar (scalar scalar_norm)
open GaussianRationalMetric (qnormSq)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGramProducer (ratio)
open TerminalLiftLevel (selected_squares)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t I : PTm 1) {w : PTm 1}

def primeFactor (N ε : PTm 1) :=
  let a := ZT.ofNat (Aw N)
  let b := ZT.ofNat (Bw N)
  below ε one (code a b) (code a (-b))

def branchScalar (ε : PTm 1) :=
  let N := level s x t I
  scalar (primeFactor N ε) N (degree s x t) (quo (allowance s x t) two)

theorem primeFactor_norm (ε : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I) :
    let N := level s x t I
    Γ ⊢[PRAAx] normSq (primeFactor N ε) ≐ N := by
  intro N
  have base := (normSq_code_ofNat (Γ := Γ) (Aw N) (Bw N)).eqTrans (selected_squares s x t w I orig cert)
  dsimp only [primeFactor]
  ipra_cases lt_or_le ε one as [pos,neg] with [base]
  · ipra_rw [of_lt _ _ pos] using [subst_normSq]
    exact base
  · ipra_rw [of_le _ _ neg] using [subst_normSq]
    exact (normSq_code_neg_im _ _).eqTrans base

theorem branchScalar_norm (ε : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I) :
    Γ ⊢[PRAAx] qnormSq (branchScalar s x t I ε) ≐ ratio one (divisor s x t I) := by
  have hn := le_trans Common.one_le_two (prime_of_test cert.andE₂.andE₂.andE₁).andE₁
  exact scalar_norm (primeFactor_norm s x t I ε orig cert) hn (pw_one_le hn _)
    (level_power_degree_even s x t I srcF srcG six large)

#print axioms primeFactor_norm
#print axioms branchScalar_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
