import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableChart

/-! Detect poles of the charged matrix by divisibility in the original coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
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
open TerminalIndexSplit (reciprocal gain_of_inside directCost directPos directNeg direct_ratio chargedAction)
open RationalPrimeValuation (subst_ratio)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem by_entries (p a b A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (integralMatrix p (dilate (ratio p a b) A m) m) (paid p a b A m) := by
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp]
    apply (matrix_iff _ _ _ _ _ hp).iffMpr
    unfold matrix row
    ipra_enter [hi,hj] with [h] using [subst_integralMatrix,subst_dilate,subst_ratio]
    ipra_scope [i,j] sh Δ shifting [p,a,b,A,m]
    exact TerminalLocalCoefficient.transfer p' (dilate_entry (ratio p' a' b') A' m' i j hi hj).eqSymm
      (TerminalIndexedLattice.at_cell _ _ _ _ _ h hi hj)
  · ipra_enter [h] with [hp]
    exact scaled_integral _ _ _ _ ((matrix_iff _ _ _ _ _ hp).iffMp h)

theorem standard_iff (s : SourceData) (τ h r : PTm 1) (f : Data 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (integralMatrix p (chargedAction s τ h r f p x) (scalarAt f.degree x))
      (paid p (directPos s τ h r p x) (directNeg s r p x) (scalarAt (f.A r) x) (scalarAt f.degree x)) := by
  unfold chargedAction
  ipra_rw [direct_ratio s τ h r p x hp] using [subst_dilate,subst_integralMatrix,subst_paid]
  exact by_entries _ _ _ _ _ hp

#print axioms by_entries
#print axioms standard_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
