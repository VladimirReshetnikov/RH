import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindowCosts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourTables

/-! A bound for the linear part of the contour model from prescribed
bounds for the two free coefficients. The denominator of the anchor
approximation does not enter this cap. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPolyCap

open_ipra
open LeanProofs.IPRA.Analysis
open FinitePolePilotChain (diskCap)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalL1 (baseBound initial_bounded)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (qone_bounded)
open RationalArgmin (denominator_positive)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (numeratorOf)
open RHContourWindowCosts (radius)
open WeightedContourTables (polyTable polySlope polyConstant chartOne poly_table_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (x : PTm n) := positivePart (numeratorOf (baseBound x))

def cap (J H rb f r0 U V : PTm n) :=
  let F := coordinate f
  let B := coordinate rb
  let C := coordinate r0
  F*(V+U)*(two*radius J H+one)+(one+F*(U*(B+(C+(C+one)))+V*C))

ipra_subst coordinate [positivePart,numeratorOf,baseBound]
ipra_subst cap [radius]

private theorem fixed (x : PTm n) : Γ ⊢[PRAAx] bounded x (coordinate x) one :=
  bounded_radius_mono _ _ _ _ _ (denominator_positive _) (le_refl _)
    (mul_le_mul_left _ (denominator_positive _)) (initial_bounded x)

theorem bound (J H K rb κ f r0 U V : PTm n)
    (hK : Γ ⊢[PRAAx] bounded K U one) (hκ : Γ ⊢[PRAAx] bounded κ V one) :
    Γ ⊢[PRAAx] diskCap (polyTable K rb κ f r0) (two*radius J H+one) one (cap J H rb f r0 U V) one := by
  let F := coordinate f
  let B := coordinate rb
  let C := coordinate r0
  refine poly_table_cap K rb κ f r0 _ (F*(V+U)) (one+F*(U*(B+(C+(C+one)))+V*C)) ?_ ?_
  · unfold polySlope F
    ipra_bound_arith with [fixed f]
  · unfold polyConstant chartOne F B C
    ipra_bound_arith with [fixed f,fixed rb,fixed r0,qone_bounded]

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPolyCap
