import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHarmonicAmplitude
import IPRADerivations.Analysis.Series.Harmonic.GaussianHarmonicPrefixDistance

/-!
# The vertical increment of a literal Dirichlet prefix at real part at least one

Let `1 ≤ b ≤ a`, so that the real part `a/b` is at least one, and let the ordinate move from
`tpos/D - tneg/D` to `(tpos+1)/D - tneg/D`.

* `row_increment`: the increment of the `N`-th row `χ(N)·N^(-s)` of the literal prefix is within

      2·errorNumerator B D p s / (errorDenominator D p s · N)

  of the linearized row `linearRow … N`, for `N ≤ 2^B` and `B ≤ D`.
* `prefix_increment`: the increment of the literal prefix of length `X ≤ 2^B` is within

      2·errorNumerator B D p s · (1+B) / errorDenominator D p s

  of the sum of the linearized rows.

These are the statements of `RetainedRawPrefixOrdinateIncrement.row_increment` and
`.prefix_increment` with the hypothesis `2·b ≤ a` weakened to `b ≤ a`. The amplitude of a row is
then only `2/N`, and the second-order errors of the rows are summed harmonically, which costs the
factor `1+B`.
-/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHarmonicIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeFactor (primeSample)
open ChangedLevelPrimePrefix (prefixData source_row)
open ComplexQuarticVariation (weight)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedPhaseIncrementSamples (errorDenominator errorNumerator linearSample
  literal_phase_increment subst_errorDenominator subst_errorNumerator)
open RetainedRawPrefixOrdinateIncrement (amplitude linearBody linearData linearRow linear_body_at
  subst_linearData)
open PrimeWindowTowerHarmonicAmplitude (harmonic_amplitude)
open PrimeRemainderHarmonicDistance (harmonicRows prefix_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The increment of one row at real part at least one.** The same sampled real and character
factors pay a harmonic share `1/N` of the adjacent-ordinate phase error. -/
theorem row_increment (q o c K p s a b tpos tneg D N B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (primeSample q o c K p N a b (succ tpos) tneg D)
        (primeSample q o c K p N a b tpos tneg D))
      (linearRow q o c K s a b tpos tneg D N) (two*errorNumerator B D p s)
      (errorDenominator D p s*N) :=
  let A := amplitude q o c K a b N
  let u := ComplexPhase.sample p N (succ tpos) tneg D
  let v := ComplexPhase.sample p N tpos tneg D
  let t := linearSample s N tpos tneg D
  bound_congr
    ((qsub_congr
      ((qsub_congr (qmul_associative (sample q o c N) (weight K a b N) u).eqSymm
        (qmul_associative (sample q o c N) (weight K a b N) v).eqSymm).eqTrans
        (multiplication_difference A u v)) (.eqRefl _)).eqTrans
      (multiplication_difference A (qsub u v) t)).eqSymm
    (.eqRefl _) (mul_comm N _)
    (bounded_product A (qsub (qsub u v) t) two N (errorNumerator B D p s) (errorDenominator D p s)
      hN (positive_product _ _ (positive_product _ _ (positive_product _ _ hD hD) (unit_positive p))
        (unit_positive s))
      (harmonic_amplitude q o c K a b N hq ho hc hb ha hN)
      (literal_phase_increment N tpos tneg D B p s hN hD hB hBD))

/-- **The increment of the literal prefix at real part at least one.** The literal finite prefix
of length `X ≤ 2^B` changes by the sum of the linearized rows, up to the row error budget times
`1+B`. -/
theorem prefix_increment (q o c K p s a b tpos tneg D X B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le X (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (shortPrefix X q o c K p a b (succ tpos) tneg D)
        (shortPrefix X q o c K p a b tpos tneg D))
      (sum linearBody X (linearData q o c K s a b tpos tneg D))
      ((two*errorNumerator B D p s)*(one+B)) (errorDenominator D p s) :=
  let x := prefixData q o c K p a b (succ tpos) tneg D
  let y := prefixData q o c K p a b tpos tneg D
  let z := linearData q o c K s a b tpos tneg D
  let C := errorNumerator B D p s
  let E := errorDenominator D p s
  let f := GaussianRationalQuadratureDifference.differenceBody body body
  distance_congr (GaussianRationalQuadratureDifference.finite_sum_difference body body X x y)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (prefix_distance f linearBody X (two*C) E B (pairT x y) z
      (positive_product _ _ (positive_product _ _ (positive_product _ _ hD hD) (unit_positive p))
        (unit_positive s))
      (by
        ipra_enter [hi] with [hqs := hq, hos := ho, hcs := hc, hbs := hb, has := ha, hDs := hD,
          hBs := hB, hBDs := hBD] using [x, y, z, C, E]
        exact distance_congr
          ((GaussianRationalQuadratureDifference.difference_body_at body body (var 0) _ _).eqTrans
            (qsub_congr
              (source_row _ _ _ _ _ _ _ (succ _) _ _ (var 0) hqs)
              (source_row _ _ _ _ _ _ _ _ _ _ (var 0) hqs))).eqSymm
          (linear_body_at _ _ _ _ _ _ _ _ _ _ (var 0)).eqSymm (.eqRefl _) (.eqRefl _)
          (row_increment _ _ _ _ _ _ _ _ _ _ _ (succ (var 0)) _ hqs hos hcs hbs has
            (Common.one_le_succ _) hDs (le_trans hi hBs) hBDs))
      hB)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHarmonicIncrement
