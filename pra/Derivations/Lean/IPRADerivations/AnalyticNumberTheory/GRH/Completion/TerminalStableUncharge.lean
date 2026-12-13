import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableConjugate

/-! Recover entry divisibilities from any preserved basis by scaling its coordinate matrix back. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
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

def certificate (p a b A B U m : PTm n) :=
  nonzero (determinant B m) ⋏ maps A B U m ⋏ paid p a b U m

def chart (p a b A B m : PTm n) :=
  Fm.ex (certificate (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift A)
    (Syn.shift B) (var 0) (Syn.shift m))

ipra_subst certificate [subst_nonzero,subst_determinant,subst_maps,subst_paid]
ipra_subst chart [subst_certificate,Syn.shift_subst,Syn.subst_shift]

theorem uncharge (p a b A B T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] preserves p (dilate (ratio p a b) A m) B T m) :
    Γ ⊢[PRAAx] certificate p a b A B (dilate (ratio p b a) T m) m := by
  have v := gain_of_inside p (ratio p a b) (ratio p b a) (lift A m) B T m hp
    (reciprocal _ _ _ hp)
    (TerminalLatticeMap.change_action (symm (dilate_lift _ _ _)) h.andE₂)
  exact .andI h.andE₁ (.andI v.andE₁ ((matrix_iff _ _ _ _ _ hp).iffMpr v.andE₂))

theorem chart_iff (p a b A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (invariant p (dilate (ratio p a b) A m) B m) (chart p a b A B m) := by
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp]
    ipra_obtain t := h with [hp] using [subst_prime,subst_preserves,subst_dilate,subst_ratio,subst_chart]
    ipra_scope T sh Δ shifting [p,a,b,m]
    refine .exI (dilate (ratio p' b' a') T m') ?_
    simp only [subst_certificate,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact uncharge _ _ _ _ _ _ _ hp t
  · ipra_enter [h] with [hp]
    ipra_obtain t := h with [hp] using [subst_prime,subst_certificate,subst_dilate,subst_ratio,subst_invariant]
    ipra_scope U sh Δ shifting [p,a,b,m]
    refine .exI (dilate (ratio p' a' b') U m') ?_
    simp only [subst_preserves,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact .andI t.andE₁ (.andI (scaled_integral _ _ _ _ ((matrix_iff _ _ _ _ _ hp).iffMp t.andE₂.andE₂))
      (transport _ _ _ _ _ t.andE₂.andE₁))

#print axioms uncharge
#print axioms chart_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
