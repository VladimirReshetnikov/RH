import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHarmonicAmplitude
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHarmonicPrefixDistance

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
open PrimeWindowTowerHarmonicPrefixDistance (harmonicRows prefix_distance)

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
      (errorDenominator D p s*N) := by
  let A := amplitude q o c K a b N
  let u := ComplexPhase.sample p N (succ tpos) tneg D
  let v := ComplexPhase.sample p N tpos tneg D
  let t := linearSample s N tpos tneg D
  let C := errorNumerator B D p s
  let E := errorDenominator D p s
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hD hD) (unit_positive p))
      (unit_positive s)
  have step : Γ ⊢[PRAAx] qsub (primeSample q o c K p N a b (succ tpos) tneg D)
      (primeSample q o c K p N a b tpos tneg D) ≐ qmul A (qsub u v) :=
    (qsub_congr (qmul_associative (sample q o c N) (weight K a b N) u).eqSymm
      (qmul_associative (sample q o c N) (weight K a b N) v).eqSymm).eqTrans
        (multiplication_difference A u v)
  have error := bounded_product A (qsub (qsub u v) t) two N C E hN hE
    (harmonic_amplitude q o c K a b N hq ho hc hb ha hN)
    (literal_phase_increment N tpos tneg D B p s hN hD hB hBD)
  exact bound_congr
    ((qsub_congr step (.eqRefl _)).eqTrans (multiplication_difference A (qsub u v) t)).eqSymm
    (.eqRefl _) (mul_comm N E) error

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
      ((two*errorNumerator B D p s)*(one+B)) (errorDenominator D p s) := by
  let x := prefixData q o c K p a b (succ tpos) tneg D
  let y := prefixData q o c K p a b tpos tneg D
  let z := linearData q o c K s a b tpos tneg D
  let C := errorNumerator B D p s
  let E := errorDenominator D p s
  let f := GaussianRationalQuadratureDifference.differenceBody body body
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hD hD) (unit_positive p))
      (unit_positive s)
  have rows : Γ ⊢[PRAAx] harmonicRows f linearBody X (two*C) E (pairT x y) z := by
    ipra_enter [hi] with [hqs := hq] using [Fm.subst_eq, PTm.subst_succ, PTm.subst_pred]
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh X) :: Γ.map Fm.shift
    have hos : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
      simpa only [Δ,sh,Syn.shift,GeneratedExponentTables.subst_count] using (Order.shift_lt ho).wk
    have hcs : Δ ⊢[PRAAx] le (num 552) (sh c) := by
      simpa only [Δ,sh,Syn.shift,PTm.subst_num] using (Order.shift_le hc).wk
    have hBs : Δ ⊢[PRAAx] le (sh X) (unit (sh B)) := by
      simpa only [Δ,sh,Syn.shift,subst_unit] using (Order.shift_le hB).wk
    have hvalue := row_increment (sh q) (sh o) (sh c) (sh K) (sh p) (sh s) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh D) (succ i) (sh B) hqs hos hcs (Order.shift_one_le hb).wk
      (Order.shift_le ha).wk (Common.one_le_succ _) (Order.shift_one_le hD).wk (le_trans hi hBs)
      (Order.shift_le hBD).wk
    have next := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (succ (sh tpos))
      (sh tneg) (sh D) i hqs
    have base := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg)
      (sh D) i hqs
    have left := (GaussianRationalQuadratureDifference.difference_body_at body body i _ _).eqTrans
      (qsub_congr next base)
    have right := linear_body_at (Γ := Δ) (sh q) (sh o) (sh c) (sh K) (sh s) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh D) i
    simpa only [harmonicRows,sh,i,Δ,f,x,y,z,C,E,Syn.shift,subst_pairT,PTm.subst_mul,
      PTm.subst_succ,PTm.subst_zero,subst_linearData,ChangedLevelPrimePrefix.subst_prefixData,
      subst_errorNumerator,subst_errorDenominator] using
        distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) hvalue
  have result := prefix_distance f linearBody X (two*C) E B (pairT x y) z hE rows hB
  exact distance_congr
    (GaussianRationalQuadratureDifference.finite_sum_difference body body X x y)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHarmonicIncrement
