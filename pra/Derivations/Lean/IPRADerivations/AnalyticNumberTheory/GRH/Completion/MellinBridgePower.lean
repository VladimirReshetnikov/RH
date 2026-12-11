import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinEulerPower
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoffClock

/-!
# The Mellin atom against the weighted phase of the class sum

The prime Mellin quadrature of `PrimeRemainderMellinFiniteDirichlet` is written at a parameter
`z/B` with `z/B = −s`; its Dirichlet atom at the integer `N` is

  `atom p z B N 1 = (1/(z/B))·(1/(z/B + 1))·N^{(z/B+1)−1}`,

that is `N^{−s}/(s(s−1))`. The class sum of `StageOneOverlapClassSum` is written with the weighted
phase `weightedPhase K p a b u v den N`, the sampled value of `N^{−s}` at
`s = a/b + i·(u−v)/den`. This module ties the two together at the point

  `z = mellinPoint a b u v den = −(den·a + i·b·(u−v))`,   `B = b·den`.

* `atom_factor_bound`: the factor `atomFactor z B = (1/(z/B))·(1/(z/B+1))` has modulus at most
  `B²` when both `z` and `z + B` are separated from `0` (the `separated` conditions of the Mellin
  quadrature).
* `atom_against_phase`: the Mellin atom at `N` is within `B²·(rowCost N … + 2)/2^p` of
  `atomFactor z B · weightedPhase K p a b u v den N`, provided the root clock `K` is at least
  `rawClock p b` (from `PrimeRemainderMellinEulerPower.actual_weighted_phase`).
* `raw_clock_paid`: the common root clock `cutoffClock X p p a b u v den` of the Euler heads (the
  clock `StageOneOverlapClassSum.headClock` is of this form) is at least `rawClock p b` once
  `X ≥ 1`.
* `point_gap`: the strict-right margin `gap z B W` of the Mellin quadrature (`Re s ≥ 1 + 1/W`)
  holds at `z = mellinPoint a b u v den`, `B = b·den` whenever `b < a` and `b ≤ W`.

Not proved here: nothing about the size of `rowCost N …` (it is the explicit modulus of the
names of the real power and of the phase at `N`); the separation conditions of `atomFactor` are
hypotheses, as in the Mellin quadrature itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgePower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse inverse_bound separated)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrimeRemainderMellinDirichletAtom (atom)
open PrimeRemainderMellinEulerPower (spectralNumerator actual_weighted_phase)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (rowCost)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_row)
open RetainedVaryingEulerCoefficient (clock_at coefficient_clock_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The Mellin numerator `z` with `z/(b·den) = −s` for `s = a/b + i·(u−v)/den`. -/
def mellinPoint (a b u v den : PTm n) : PTm n :=
  ComplexLogarithmRemainder.neg (spectralNumerator a b u v den)

/-- The rational factor `1/((z/B)(z/B+1))` of the Mellin atom; it is `1/(s(s−1))` at `z/B = −s`. -/
def atomFactor (z B : PTm n) : PTm n := qmul (inverse z B) (inverse (shifted z B) B)

theorem atom_factor_bound (z B : PTm n) (s : Γ ⊢[PRAAx] separated z B)
    (s' : Γ ⊢[PRAAx] separated (shifted z B) B) :
    Γ ⊢[PRAAx] bounded (atomFactor z B) (B*B) one :=
  GaussianRationalReciprocal.bounded_product_one (inverse_bound z B s) (inverse_bound _ B s')

/-- **Power bridge.** The Mellin atom at the integer `N` is the atom factor times the weighted
phase of the class sum, up to `B²·(rowCost N … + 2)/2^p`. -/
theorem atom_against_phase (p K N a b u v den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (paid : Γ ⊢[PRAAx] le (rawClock p b) K)
    (s : Γ ⊢[PRAAx] separated (mellinPoint a b u v den) (b*den))
    (s' : Γ ⊢[PRAAx] separated (shifted (mellinPoint a b u v den) (b*den)) (b*den)) :
    Γ ⊢[PRAAx] distanceBounded (atom p (mellinPoint a b u v den) (b*den) N one)
      (qmul (atomFactor (mellinPoint a b u v den) (b*den)) (ComplexQuarticVariation.weightedPhase K p a b u v den N))
      ((b*den*(b*den))*(rowCost N a b u v den+two)) (unit p) :=
  distance_mul_left_one (unit_positive p) (atom_factor_bound _ _ s s')
    (distance_symmetric _ _ _ _ (unit_positive p) (actual_weighted_phase p K N a b u v den hN hb hd paid))

/-- The common root clock of the Euler heads pays the raw clock of the weighted phase. -/
theorem raw_clock_paid (X p a b u v den : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (rawClock p b) (cutoffClock X p p a b u v den) := by
  refine le_trans ?_ (le_trans (clock_at (succ zero) _ p a b u v den (succ zero)
    (coefficient_clock_valid (Γ := Γ) p (succ zero) a b u v den) (le_refl _))
    (clock_accepts_row X p p a b u v den zero hX))
  unfold ChangedLevelPrimeFactor.rowClock rawClock RawCharacterNamedBaseProduct.productClock
    GaussianFastValueCut.exponent RawCharacterRealWeightAgreement.comparisonBit
  exact add_le_add_right _ (Order.succ_le_succ (mul_le_mul_right b (le_add_right p _)))

/-- A certified lower margin `1/g` also works for every larger denominator
`W ≥ g`. The mesh denominator `b` need not be smaller than `W`. -/
theorem point_gap_of_rate (a b u v den g W : PTm n)
    (ha : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap g a b) (hW : Γ ⊢[PRAAx] le g W) :
    Γ ⊢[PRAAx] PrimeRemainderMellinStrictRight.gap (mellinPoint a b u v den) (b*den) W := by
  have h : Γ ⊢[PRAAx] le (succ W*b) (W*a) := by
    ipra_rw [eq_add_of_le hW]
    ipra_le! with [ha.andE₂, mul_le_mul_left (monus W g) ha.andE₁]
  have ea := natEq (eq_add_of_le h)
  apply zle_of_toZ (den*monus (W*a) (succ W*b))
  simp only [mellinPoint,spectralNumerator,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat,
    GaussianRootAlgebra.re_neg,GaussianRootAlgebra.re_add,GaussianRootAlgebra.re_scale,
    GaussianDominantPairAlgebra.radiusNumerator,ComplexPhase.numerator,ComplexLogarithmRemainder.eval_re_code]
  ipra_lc (-𝔞 den)*ea

/-- **Gap matching.** The strict-right margin `Re s ≥ 1 + 1/W` of the Mellin quadrature at the
point of the class sum, from `b < a` and `b ≤ W`. -/
theorem point_gap (a b u v den W : PTm n) (ha : Γ ⊢[PRAAx] lt b a) (hW : Γ ⊢[PRAAx] le b W) :
    Γ ⊢[PRAAx] PrimeRemainderMellinStrictRight.gap (mellinPoint a b u v den) (b*den) W := by
  exact point_gap_of_rate a b u v den b W
    (.andI (le_of_lt ha) (by ipra_le! with [mul_le_mul_left b ha])) hW

#print axioms point_gap_of_rate
#print axioms point_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgePower
