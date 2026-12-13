import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableEntries

/-! A single change of basis reduces the charged matrix test to the unweighted action and ordinary integer arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalPrimeValuation (nonzero subst_nonzero ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedMatrix (lift subst_lift refl symm compose assoc trans mul same)
open TerminalIndexedCompanion (unit)
open TerminalIndexSplit (dilate subst_dilate scaleMatrix dilate_lift dilate_entry scaled_coordinates)
open TerminalWeightedOrbit (maps subst_maps)
open TerminalWeightedScalar (matrix row get subst_matrix)
open TerminalIndexedValuation (pays subst_pays scaled)
open TerminalIndexedCharge (weight)
open TerminalPrimeRecurrence (divides pays_iff)
open TerminalWeightedLocal (weighted subst_weighted)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Valuation (val)
open FactorVector (subst_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_cell (p a b U m i j : PTm n) (h : Γ ⊢[PRAAx] paid p a b U m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] price p a b (cell U i j) := by
  ipra_specialize h at i as t with [hi] using [paid,subst_line]
  ipra_elim t at j with [hj] using [line,subst_price,subst_cell]

theorem matrix_iff (p a b U m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (paid p a b U m) (matrix p (ratio p a b) U m) := by
  refine .andI ?_ ?_
  · unfold matrix row
    ipra_enter [h,hi,hj] with [hp] using [subst_prime,subst_paid,RationalPrimeValuation.subst_ratio]
    exact (price_iff _ _ _ _ hp).iffMp (at_cell _ _ _ _ _ _ _ h hi hj)
  · unfold paid line
    ipra_enter [h,hi,hj] with [hp] using [subst_prime,subst_matrix,RationalPrimeValuation.subst_ratio]
    exact (price_iff _ _ _ _ hp).iffMpr (get _ _ _ _ _ _ h hi hj)

theorem unscaled (p a b A B U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (e : Γ ⊢[PRAAx] maps A B U m)
    (h : Γ ⊢[PRAAx] paid p a b U m) :
    Γ ⊢[PRAAx] admits p (dilate (ratio p a b) A m) m :=
  of_coordinates _ _ _ _ _ _ hn e ((matrix_iff _ _ _ _ _ hp).iffMp h)

#print axioms at_cell
#print axioms matrix_iff
#print axioms unscaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
