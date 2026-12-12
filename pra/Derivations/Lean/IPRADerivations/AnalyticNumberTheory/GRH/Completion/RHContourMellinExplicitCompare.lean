import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicit

/-! Weight the three finite quadrature estimates in the literal
explicit part of the right-edge Mellin comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinExplicitCompare

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightValue (explicitPart)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourMellinExplicit (bar barData explicit log plain)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (A C : PTm n) := A*num 11+num 111+C*num 10

theorem explicit_against_value (g : Grid) (t z B : PTm 1) (N x p C E K κ f s β A H m : PTm n)
    (hK : Γ ⊢[PRAAx] bounded K A one) (hκ : Γ ⊢[PRAAx] bounded κ H one)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (barrier : Γ ⊢[PRAAx] distanceBounded (sum (bar g t z B) N (barData x p C E))
      (reciprocal (qsub s β)) (num 11) (unit m))
    (logarithm : Γ ⊢[PRAAx] distanceBounded (sum (log g t z B) N x)
      (qmul (reciprocal (qsub s qone)) (reciprocal (qsub s qone))) (num 111) (unit m))
    (unweighted : Γ ⊢[PRAAx] distanceBounded (sum (plain g t z B) N x)
      (reciprocal (qsub s qone)) (num 10) (unit m)) :
    Γ ⊢[PRAAx] distanceBounded (explicit g t z B N x p C E K κ f) (explicitPart K β κ f s) (cost A H) (unit m) := by
  let U := unit m
  have hU := unit_positive (Γ := Γ) m
  exact sum_distance _ _ _ _ _ _ U hU
    (sum_distance _ _ _ _ _ _ U hU (distance_mul_left_one hU hK barrier)
      (multiply_distance_bound _ _ _ _ U hU hf logarithm))
    (distance_mul_left_one hU hκ unweighted)

#print axioms explicit_against_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinExplicitCompare
