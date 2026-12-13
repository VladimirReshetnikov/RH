import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableUncharge

/-! Characterize the charged action by divisibilities of the original matrix in a locally chosen basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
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

def charts (p a b A m : PTm n) :=
  Fm.ex (chart (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift A)
    (var 0) (Syn.shift m))

ipra_subst charts [subst_chart,Syn.shift_subst,Syn.subst_shift]

theorem charts_iff (p a b A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (admits p (dilate (ratio p a b) A m) m) (charts p a b A m) := by
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp]
    ipra_obtain t := h with [hp] using [subst_prime,subst_invariant,subst_dilate,subst_ratio,subst_charts]
    refine .exI (var 0) ?_
    simp only [subst_chart,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact (chart_iff _ _ _ _ _ _ hp).iffMp t
  · ipra_enter [h] with [hp]
    ipra_obtain t := h with [hp] using [subst_prime,subst_chart,subst_dilate,subst_ratio,subst_admits]
    refine .exI (var 0) ?_
    simp only [subst_invariant,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact (chart_iff _ _ _ _ _ _ hp).iffMpr t

theorem actual_iff (s : SourceData) (τ h r : PTm 1) (f : Data 1) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (admits p (chargedAction s τ h r f p x) (scalarAt f.degree x))
      (charts p (directPos s τ h r p x) (directNeg s r p x) (scalarAt (f.A r) x) (scalarAt f.degree x)) := by
  unfold chargedAction
  ipra_rw [direct_ratio s τ h r p x hp] using [subst_dilate,subst_admits,subst_charts]
  exact charts_iff _ _ _ _ _ hp

#print axioms charts_iff
#print axioms actual_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
