import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartHorner
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedStandard

/-! The discarded Horner chart_prefix needs only one multiplier on the
element coefficients. There is no power of that multiplier, nor
a separate allowance for the number of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open RationalPolynomialGaussianEmbedding (horner horner_zero horner_succ subst_horner)
open TerminalWeightedLocal (weighted subst_weighted congr empty sum right)
open TerminalWeightedScalar (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem chart_prefix (p w A m y j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hy : Γ ⊢[PRAAx] integral p y)
    (a : Γ ⊢[PRAAx] matrix p w A m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] weighted p w (horner (entry A (slot m zero)) y j) := by
  ipra_induct_upto j (by exact ⟨trivial,trivial⟩) using [subst_weighted,subst_horner,subst_entry,slot]
  · exact congr _ (.eqRefl _) (horner_zero _ _) (empty _ _ hp)
  · ipra_step [ih,hk] with [hp,hm,hy,a,hj] using [Fermat.subst_prime,subst_integral,
      subst_weighted,subst_horner,subst_entry,subst_matrix,slot]
    have e := TerminalWeightedScalar.get _ _ _ _ _ _ a (slot_range _ zero hm) (le_trans hk hj)
    exact congr _ (.eqRefl _) (horner_succ _ _ _)
      (sum _ _ _ _ hp (right _ _ _ _ hp ih hy) e)

theorem weighted_quotient (p w F H T m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] input F H m zero zero) (ht : Γ ⊢[PRAAx] good p T m)
    (hf : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m)
    (hw : Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p w H m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] weighted p w (quotient F H T m i j) := by
  ipra_specialize ht at i as u with [hi] using [good,subst_integral,subst_entry]
  exact chart_prefix _ _ _ _ _ _ hp h.andE₁ u
    (TerminalWeightedStandard.matrix p w F H m hp h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hf hw) hj

#print axioms chart_prefix
#print axioms weighted_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
