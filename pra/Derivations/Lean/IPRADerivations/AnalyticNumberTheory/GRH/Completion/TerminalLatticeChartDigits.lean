import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedDenominator

/-! Compute a common multiplier from the denominators of the m coefficients
of the element. No denominators of later powers or quotient rows are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicNorm (input)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero ratio value_ratio)
open RationalSupMetric (denominatorOf)
open TerminalIndexedCompanion (unit)
open TerminalIndexedLattice (walk)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def budgetBody : PTm 2 :=
  val (fstT (var 1)) (denominatorOf (cell (sndT (var 1)) (var 0) zero))

def digits (p H m : PTm n) := ap2 (sumF budgetBody) m (pairT p H)
def multiplier (p H m : PTm n) := ratio p (digits p H m) zero

ipra_subst digits
ipra_subst multiplier [ratio,subst_digits]

private theorem read (p H i : PTm n) :
    Γ ⊢[PRAAx] inst2 budgetBody i (pairT p H) ≐ val p (denominatorOf (cell H i zero)) := by
  ipra_eval [budgetBody,FactorVector.subst_val]

theorem clear_coefficients (p H m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p (multiplier p H m) H m := by
  unfold TerminalWeightedCompanion.rows
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_multiplier,TerminalWeightedLocal.subst_weighted,subst_cell]
  ipra_scope i sh Δ shifting [p,H,m]
  have e := le_congr (read p' H' i) (.eqRefl _) (term_le_sum budgetBody hi)
  exact TerminalIndexedDenominator.clear _ _ _ hp e

theorem split_of_samples (p F H c T m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] input F H m zero zero) (ht : Γ ⊢[PRAAx] good p T m)
    (hn : Γ ⊢[PRAAx] nonzero (cost (vandermonde T m) m))
    (hf : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m)
    (a : Γ ⊢[PRAAx] allSamples p F H c (multiplier p H m) T m) :
    Γ ⊢[PRAAx] integralMatrix p (product (vandermonde T m) (walk (action F H c m) (unit m) m i) m) m :=
  split_of_values p F H c _ T m i hp h ht hn (value_ratio p (digits p H m) zero hp).andE₁ hf
    (clear_coefficients p H m hp) a

#print axioms clear_coefficients
#print axioms split_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
