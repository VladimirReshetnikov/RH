import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceWorst

/-! Translate invariance on a prescribed rational basis into ordinary prime-power divisibilities on its unscaled coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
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

def price (p a b x : PTm n) :=
  dvd (pw p (monus (val p (denominatorOf x) + b) a)) (zabs (numeratorOf x))

def line (p a b U m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ price (Syn.shift p) (Syn.shift a) (Syn.shift b)
    (cell (Syn.shift U) (Syn.shift i) (var 0)))

def paid (p a b U m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ line (Syn.shift p) (Syn.shift a) (Syn.shift b)
    (Syn.shift U) (Syn.shift m) (var 0))

ipra_subst price [dvd,subst_val]
ipra_subst line [subst_price,Syn.shift_subst,Syn.subst_shift]
ipra_subst paid [subst_line,Syn.shift_subst,Syn.subst_shift]

theorem price_iff (p a b x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (price p a b x) (weighted p (ratio p a b) x) := by
  have c := scaled p x a b one hp
  have d := pays_iff p x a b one hp
  have e : Γ ⊢[PRAAx] Fm.iff (divides p x a b one) (weighted p (weight p a b one) x) :=
    .andI (.impI (c.wk.iffMp (d.wk.iffMpr .hyp0))) (.impI (d.wk.iffMp (c.wk.iffMpr .hyp0)))
  unfold divides TerminalPrimeRecurrence.demand weight at e
  ipra_rw [one_mul a,one_mul b] at e using [dvd,subst_weighted,RationalPrimeValuation.subst_ratio]
  exact e

#print axioms price_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
