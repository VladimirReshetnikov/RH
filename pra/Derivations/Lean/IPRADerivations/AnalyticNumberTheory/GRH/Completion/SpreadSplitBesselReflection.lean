import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassHermitian
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianFrobeniusBound
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale

/-! At scale 16d the two orientations of the Hermitian part
use up a factor of 32d. Choose one root denominator before
the off-diagonal entries or their weights have been supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalConjugation (point_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SpreadClassPairing (reflect)
open SpreadGramError (quotient unitFraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reserve (G d : PTm n) := succ (d*(G*two))

ipra_subst reserve

theorem fraction_bound (t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] bounded (unitFraction t) one t := by
  apply GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ ht ht
    (GaussianRationalHorner.ofGaussian_represents _ _ ht)
  ipra_rw [ComplexLogarithmRemainder.normSq_one]
  ipra_le!

theorem reflection (x y a b c R D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded x a R D) (e : Γ ⊢[PRAAx] distanceBounded y b R D) :
    Γ ⊢[PRAAx] distanceBounded (reflect c a b) (reflect c x y) (c*(R+R)) D := by
  apply distance_symmetric _ _ _ _ hd
  exact distance_mul_left_one hd (GaussianNamedNaturalScale.natural_point_bound c)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hd h (point_distance _ _ _ _ hd e))

theorem orientation (x y a b G d W : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] le (reserve G d) W)
    (h : Γ ⊢[PRAAx] distanceBounded x a (G*two) (d*W))
    (e : Γ ⊢[PRAAx] distanceBounded y b (G*two) (d*W)) :
    Γ ⊢[PRAAx] bounded (quotient (num 32) (reflect (num 16*d) a b)
      (reflect (num 16*d) x y)) one d := by
  have t : Γ ⊢[PRAAx] le one (num 32) := by ipra_le!
  have hdw := Common.one_le_mul d W hd (le_trans (Common.one_le_succ _) hw)
  have cost := reflection x y a b (num 16*d) _ _ hdw h e
  unfold reserve at hw
  have r := mul_le_mul_left d (le_of_lt hw)
  refine GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ t hdw) hd ?_
    (bounded_product _ _ _ _ _ _ t hdw (fraction_bound _ t) cost)
  ipra_le 32*sl r

#print axioms fraction_bound
#print axioms reflection
#print axioms orientation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
