import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHarmonicIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedRawPrefixDerivativeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-!
# The order-one head as the scaled vertical increment of the literal prefix

Let `1 ≤ b ≤ a`, let the ordinate move from `tpos/D - tneg/D` to `(tpos+1)/D - tneg/D`, and let
`X ≤ 2^B` with `B ≤ D`.

* `linear_prefix_retime`: the sum of the linearized rows is within

      2·(B+6)·(1+B) / (D·2^v)

  of `(-i/D)·logarithmicHead … X`, where `logarithmicHead … X = Σ_{n ≤ X} χ(n)·log n·n^(-s)` is
  the order-one head at the phase clock `p` and the logarithm clock `l`, and `v ≤ p, l ≤ s`.
* `prefix_increment_against_head`: the scaled increment `(-i·D)·(P_X(s + i/D) - P_X(s))` of the
  literal prefix is within

      2·errorNumerator B D p s·(1+B) / (D·2^p·2^s) + 2·(B+6)·(1+B) / 2^v

  of the negative of the order-one head.
* `head_against_prefix_increment`: the same comparison with the order-one head on the left and
  the negative of the scaled increment on the right. This is the form of the hypothesis
  `increment` of `PrimeWindowTowerPrefixIncrement.logarithmic_head_against_derivative`.

These are the statements of `RetainedRawPrefixDerivativeComparison.linear_prefix_retime` and
`.raw_prefix_derivative` at an arbitrary real part `a/b ≥ 1` instead of the real part two. All row
errors are of size `1/N` and are summed harmonically.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementLogHead

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (primeSample)
open ChangedLevelCharacterSamples (sample)
open ComplexPhase (coefficient logSample subst_coefficient)
open ComplexQuarticVariation (weight)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianInverseBinomialRows (negative_congr)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_multiply sum_canonical)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianReconstructionRoots (distance_triangle)
open GeneratedExponentTables (count subst_count)
open RawCharacterFractionalLogWeight (body body_at data subst_data first_term)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedPhaseIncrementRetiming (linear_sample_retime)
open RetainedPhaseIncrementSamples (errorDenominator errorNumerator)
open RetainedRawPrefixOrdinateIncrement (amplitude linearBody linearData linearRow linear_body_at
  subst_linearData)
open RetainedRightOrdinateDifference (inverseOrdinateStep inverse_ordinate_step_bound ordinateStep
  ordinate_step_inverse)
open RetainedVaryingEulerProduct (logarithmicHead)
open PrimeWindowTowerHarmonicAmplitude (harmonic_amplitude)
open PrimeRemainderHarmonicDistance (harmonicRows prefix_distance)
open PrimeWindowTowerHarmonicIncrement (prefix_increment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One linearized row against the row of the order-one head at the Dirichlet clocks, scaled by
the step `-i/D`. -/
theorem scale_linear_row (q o c K s p l v a b tpos tneg D N B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (hps : Γ ⊢[PRAAx] le p s) (hls : Γ ⊢[PRAAx] le l s) :
    Γ ⊢[PRAAx] distanceBounded (linearRow q o c K s a b tpos tneg D N)
      (qmul (coefficient one zero D)
        (qmul (primeSample q o c K p N a b tpos tneg D) (logSample l N)))
      (two*(B+num 6)) (D*unit v*N) :=
  let A := amplitude q o c K a b N
  let f := ComplexPhase.sample p N tpos tneg D
  let g := logSample l N
  let z := coefficient one zero D
  distance_congr (.eqRefl _)
    ((((qmul_associative A z (qmul f g)).eqSymm.eqTrans
      (qmul_congr (qmul_commutative A z) (.eqRefl _))).eqTrans
      ((qmul_associative z A (qmul f g)).eqTrans
        (qmul_congr (.eqRefl _) (qmul_associative A f g).eqSymm))).eqTrans
      (qmul_congr (.eqRefl _)
        (qmul_congr (qmul_associative (sample q o c N) (weight K a b N) f) (.eqRefl _))))
    (.eqRefl _) (mul_comm N _)
    (distance_mul_left hN (positive_product _ _ hD (unit_positive v))
      (harmonic_amplitude q o c K a b N hq ho hc hb ha hN)
      (linear_sample_retime s p l v N tpos tneg D B hN hD hB hvp hvl hps hls))

/-- **The linearized sum against the order-one head.** The sum of the linearized rows of a prefix
of length `X ≤ 2^B` is the order-one head at the Dirichlet clocks times the step `-i/D`, up to a
harmonically summed retiming error. -/
theorem linear_prefix_retime (q o c K s p l v a b tpos tneg D X B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le X (unit B))
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (hps : Γ ⊢[PRAAx] le p s) (hls : Γ ⊢[PRAAx] le l s) :
    Γ ⊢[PRAAx] distanceBounded (sum linearBody X (linearData q o c K s a b tpos tneg D))
      (qmul (coefficient one zero D) (logarithmicHead q o c l K p a b tpos tneg D X))
      ((two*(B+num 6))*(one+B)) (D*unit v) :=
  let x := linearData q o c K s a b tpos tneg D
  let y := data q o c K p l a b tpos tneg D one
  let k := coefficient one zero D
  let f := multiplyBody body
  let C := two*(B+num 6)
  let E := D*unit v
  distance_congr (.eqRefl _) (sum_multiply body k X y) (.eqRefl _) (.eqRefl _)
    (prefix_distance linearBody f X C E B x (pairT k y) (positive_product D (unit v) hD (unit_positive v))
      (by
        ipra_enter [hi] with [hqs := hq, hos := ho, hcs := hc, hbs := hb, has := ha, hDs := hD,
          hBs := hB, hvps := hvp, hvls := hvl, hpss := hps, hlss := hls] using [x, y, k, C, E]
        exact distance_congr (linear_body_at _ _ _ _ _ _ _ _ _ _ (var 0)).eqSymm
          ((multiply_body_at body _ (var 0) _).eqTrans
            (qmul_congr (.eqRefl _)
              ((body_at _ _ _ _ _ _ _ _ _ _ _ one (var 0)
                  (le_congr (.eqRefl one) hqs.eqSymm (Common.one_le_succ _))).eqTrans
                (first_term _ _ _ _ _ _ (succ (var 0)) _ _ _ _ _)))).eqSymm
          (.eqRefl _) (.eqRefl _)
          (scale_linear_row _ _ _ _ _ _ _ _ _ _ _ _ _ (succ (var 0)) _ hqs hos hcs hbs has
            (Common.one_le_succ _) hDs (le_trans hi hBs) hvps hvls hpss hlss))
      hB)

private theorem inverse_step_cancels (D d : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] GaussianRationalHorner.canonical d) :
    Γ ⊢[PRAAx] qmul (inverseOrdinateStep D) (qmul (coefficient one zero D) d) ≐ qnegative d :=
  let k := inverseOrdinateStep D
  let c := ordinateStep D
  ((qmul_associative k (qnegative c) d).eqSymm.eqTrans
    (qmul_congr ((multiply_negative_right k c).eqTrans (negative_congr (ordinate_step_inverse D hD)))
      (.eqRefl _))).eqTrans
    ((GaussianInverseBinomialRows.negative_product qone d).eqSymm.eqTrans
      (negative_congr ((qmul_commutative qone d).eqTrans (qmul_one_right d hd))))

/-- **The scaled increment of the literal prefix against the order-one head.** At every real part
`a/b ≥ 1` the adjacent truncated quotient of the literal prefix of length `X ≤ 2^B`, `B ≤ D`, is
close to the negative order-one head at the same cutoff and clocks. -/
theorem prefix_increment_against_head (q o c K p s l v a b tpos tneg D X B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le X (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (hps : Γ ⊢[PRAAx] le p s) (hls : Γ ⊢[PRAAx] le l s) :
    let E := D*unit p*unit s
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep D)
        (qsub (shortPrefix X q o c K p a b (succ tpos) tneg D)
          (shortPrefix X q o c K p a b tpos tneg D)))
      (qnegative (logarithmicHead q o c l K p a b tpos tneg D X))
      ((two*errorNumerator B D p s)*(one+B)*unit v+(two*(B+num 6))*(one+B)*E) (E*unit v) :=
  let E := D*unit p*unit s
  let C := (two*errorNumerator B D p s)*(one+B)
  let M := (two*(B+num 6))*(one+B)
  have hv := unit_positive (Γ := Γ) v
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product _ _ hD (unit_positive p)) (unit_positive s)
  have hDE : Γ ⊢[PRAAx] le one (errorDenominator D p s) :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hD hD) (unit_positive p))
      (unit_positive s)
  distance_congr (.eqRefl _) (inverse_step_cancels D _ hD (sum_canonical _ _ _)) (.eqRefl _) (.eqRefl _)
    (distance_triangle _ _ _ C E M (unit v) hE hv
      (distance_radius_mono _ _ _ _ C E hDE hE
        (by dsimp only [C, E]; unfold errorDenominator; ipra_le 0)
        (distance_mul_left_one hDE (inverse_ordinate_step_bound D)
          (prefix_increment q o c K p s a b tpos tneg D X B hq ho hc hb ha hD hB hBD)))
      (distance_radius_mono _ _ _ _ M (unit v) (positive_product _ _ hD hv) hv
        (by dsimp only [M]; ipra_le 0)
        (distance_mul_left_one (positive_product _ _ hD hv) (inverse_ordinate_step_bound D)
          (linear_prefix_retime q o c K s p l v a b tpos tneg D X B hq ho hc hb ha hD hB hvp hvl
            hps hls))))

/-- **The order-one head against the negative scaled increment of the literal prefix.** This is
`prefix_increment_against_head` with the two sides exchanged and negated. -/
theorem head_against_prefix_increment (q o c K p s l v a b tpos tneg D X B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le X (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (hps : Γ ⊢[PRAAx] le p s) (hls : Γ ⊢[PRAAx] le l s) :
    let E := D*unit p*unit s
    Γ ⊢[PRAAx] distanceBounded (logarithmicHead q o c l K p a b tpos tneg D X)
      (qnegative (qmul (inverseOrdinateStep D)
        (qsub (shortPrefix X q o c K p a b (succ tpos) tneg D)
          (shortPrefix X q o c K p a b tpos tneg D))))
      ((two*errorNumerator B D p s)*(one+B)*unit v+(two*(B+num 6))*(one+B)*E) (E*unit v) :=
  let E := D*unit p*unit s
  have hZ : Γ ⊢[PRAAx] le one (E*unit v) :=
    positive_product _ _
      (positive_product _ _ (positive_product _ _ hD (unit_positive p)) (unit_positive s))
      (unit_positive v)
  distance_symmetric _ _ _ _ hZ
    (distance_congr (.eqRefl _) (negative_involution _ (sum_canonical _ _ _)) (.eqRefl _) (.eqRefl _)
      (negative_distance _ _ _ _ hZ
        (prefix_increment_against_head q o c K p s l v a b tpos tneg D X B hq ho hc hb ha hD hB
          hBD hvp hvl hps hls)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementLogHead
