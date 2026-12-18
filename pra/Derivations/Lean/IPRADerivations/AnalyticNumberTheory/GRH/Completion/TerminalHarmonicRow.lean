import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmTable
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicEntryReadback
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics

/-! Accumulating harmonic logarithms of prime powers. A zero exponent
costs nothing, even outside the factorial horizon. Thus the mesh error
depends on the sum of the exponents and does not grow with the number
of zero rows in a denominator-covering table. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHarmonicRow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (scaled_radius radius_add_same)
open GaussianEulerWeightedHalfDecay (radius_embedding)
open GaussianHarmonicIntervalPower (finite_power interval_self_zero interval_index_congr)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_triangle_same)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (natScale_congr natScale_zero)
open GaussianRationalPowerDifference (distance_refl_zero)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderHarmonicEntryReadback (nonnegative_interval_fraction)
open RationalGaussianEmbedding (embed embed_congr)
open RationalHarmonicInterval (horizon interval)
open RationalHarmonicIntervalProduct (finite_product_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def covered (M L i e : PTm n) : Fm PTm n :=
  le one e ⟶ le one i ⋏ le (horizon i one M) L

def close (M L P A E : PTm n) : Fm PTm n :=
  le one P ⋏ distanceBounded (embed (interval P one M)) (radiusPoint A (fact L)) (num 4*E) M

ipra_subst covered
ipra_subst close

theorem initial (M L : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] close M L one zero zero := by
  have hF : Γ ⊢[PRAAx] le one (fact L) := factorial_positive L
  have h : Γ ⊢[PRAAx] qzero ≐ radiusPoint zero (fact L) :=
    (natScale_zero _).eqSymm.eqTrans ((scaled_radius zero one _ hF).eqTrans
      (radius_congr (zero_mul one) (.eqRefl _)))
  exact .andI (le_refl one) (distance_congr (interval_self_zero one M).eqSymm h
    (by ipra_ring) (.eqRefl _) (distance_refl_zero qzero M hM))

theorem row (M L i e : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] le one i) (hL : Γ ⊢[PRAAx] le (horizon i one M) L) :
    Γ ⊢[PRAAx] distanceBounded (embed (interval (pw i e) one M))
      (radiusPoint (weight M L i e) (fact L)) (two*e) M := by
  have hF : Γ ⊢[PRAAx] le one (fact L) := factorial_positive L
  have point : Γ ⊢[PRAAx] embed (interval i one M) ≐ radiusPoint (logNum M (fact L) i) (fact L) :=
    (embed_congr (nonnegative_interval_fraction i one M L hi hL)).eqTrans
      ((radius_embedding _ _ hF).eqTrans (radius_congr
        (congrMonus (.eqRefl _) (congrAp2 (sumF hB) (Common.mul_one_right M) (.eqRefl _))) (.eqRefl _)))
  exact distance_congr (interval_index_congr (.eqRefl _) (Order.pw_one_base e))
    ((natScale_congr (.eqRefl e) point).eqTrans (scaled_radius _ _ _ hF)) (.eqRefl _) (.eqRefl _)
    (finite_power i one M e hi (le_refl one) hM)

theorem step (M L P A E i e : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] close M L P A E) (hc : Γ ⊢[PRAAx] covered M L i e) :
    Γ ⊢[PRAAx] close M L (P*pw i e) (A+weight M L i e) (E+e) := by
  refine .orE (zero_or_succ e) ?_ ?_
  · ipra_branch he with [h]
    have hp := (congrMul (.eqRefl P) ((congrAp2 powF he (.eqRefl i)).eqTrans
      (pw_zero i))).eqTrans (Common.mul_one_right P)
    have ha := (congrAdd (.eqRefl A) (mul_eq_zero_of_left (b := logNum M (fact L) i) he)).eqTrans
      (add_zero A)
    exact .andI (le_congr (.eqRefl _) hp.eqSymm h.andE₁)
      (distance_congr (interval_index_congr hp.eqSymm (.eqRefl _))
        (radius_congr ha.eqSymm (.eqRefl _))
        (congrMul (.eqRefl _) ((congrAdd (.eqRefl E) he).eqTrans (add_zero E)).eqSymm)
        (.eqRefl _) h.andE₂)
  · ipra_branch hs with [h,hM,hc]
    have he : _ ⊢[PRAAx] le one e := Order.zero_lt_of_eq_succ hs
    ipra_rcases hc.impE he as ⟨hi,hL⟩
    have pow := pw_one_le hi e
    have mul := finite_product_error P one (pw i e) one M h.andE₁ (le_refl one) pow (le_refl one) hM
    have plus := sum_distance _ _ _ _ _ _ _ hM h.andE₂ (row M L i e hM hi hL)
    refine .andI (Common.one_le_mul _ _ h.andE₁ pow) (distance_radius_mono_same (A := two+(num 4*E+two*e)) hM ?_ ?_)
    · ipra_le! with [he]
    · exact distance_congr (interval_index_congr (.eqRefl _) (one_mul one))
        (radius_add_same _ _ _ (factorial_positive L)) (.eqRefl _) (.eqRefl _)
        (distance_triangle_same _ _ _ _ _ _ hM mul plus)

#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHarmonicRow
