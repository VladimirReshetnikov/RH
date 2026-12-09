import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightSchedule

/-!
# The concrete twisted Mellin identity on a wide strip `1 < Re s ≤ σ`

`DecayGridConcrete.mellin_against_twisted_concrete` states the twisted Mellin identity on an explicit
grid for `b < a ≤ 3b`, with the Taylor tables of the characters on the right-hand side. This module
states it for `b < a ≤ σ·b`, `σ` an arbitrary program (the argument `S`), with the Dirichlet names on
the right-hand side (`WideRightNames`). The grid is that of `DecayGridConcrete` with the requested
precision raised by the wide bridge level (`WideRightSchedule.widePrecisionLevel`):

* `W = b`, `R = pointRadius a b j H`, `B = b²`, `E = decayCutoff q b b m`, source cutoff `N = E^b`,
  grid clock `decayClock q a b j H m` (unchanged);
* the precision `widePrecision S q d a b j H m = widePrecisionLevel S q d b E b (m+1) r₀ (decayClock …)`,
  `r₀ = bl(b⁴) + m + 1`, the Mellin precision `widePoint = headPrecision widePrecision b`;
* `wideSource`: twist `d`, modulus `q`, cutoff `N`, mesh `4·2^{widePoint}`, horizon `mesh·2^{4N}`;
* `wideGrid`: that source, offset `0`, grid clock `decayClock` (other fields as in `decayGrid`).

Result:

* `mellin_against_twisted_wide`: for `1 ≤ q`, `d` an odd prime prime to `q`, `1 ≤ b < a ≤ S·b`
  (any `j`, `H`),

      dist((count q + 1)·Q_d, I·(Σ_{o<count q} N_o(s) + principalName − Σ_{o ≤ count q} N^{(d)}_{e_o}(s))) ≤ 2^{-m}

  on `wideGrid`, at `s = a/b + i(j − bH)/b`, `I = 1/(s(s−1))`, where
  `N_o = WideRightNames.charName q o (nameClock r b) a b j (bH)` is the Dirichlet name of
  `−L'/L(s, χ_o)` and `N^{(d)}_{e_o}` that of `−L'/L(s, χ_o·(·|d))` at level `q·d`
  (`r = widePrecision …`). The right-hand side is the name-based one for every `a > b`, in
  particular for `a > 3b`, where the Taylor tables of the evaluator are out of their chart.

Not proved here (explicit hypotheses of `mellin_against_twisted_wide`): the point and twist
conditions `hq`, `hd`, `ho`, `hc`, `hb`, `ha`, `hσ`. Unlike `mellin_against_twisted_concrete`, the
ordinate conditions `j ≤ 2bH`, `H ≤ J + 8` are not needed (the names accept every ordinate). The names
are not compared here with the Taylor tables (for `a ≤ 3b` that comparison is
`StageOneOverlapLogDerivative.logarithmic_derivative_against_progression`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightConcrete

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open DecayGridConcrete (scalarAt_var gridCutoff decayClock)
open DecayGridCover (cover_of_cutoff)
open DecayGridPoint (pointRadius point_ready radius_positive)
open DecayScheduleFeasible (decayCutoff)
open MellinBridgePower (mellinPoint atomFactor)
open MellinTwistPrincipal (principalName)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headPrecision nameClock)
open WideRightNames (characterNames twistedNames)
open WideRightSchedule (widePrecisionLevel mellin_against_names_wide_scheduled)

section Programs

variable {n : ℕ}

/-- The requested precision on the wide strip: the wide level at the grid clock. -/
def widePrecision (S q d a b j H m : PTm n) : PTm n :=
  widePrecisionLevel S q d b (decayCutoff q b b m) b (succ m) (binaryLength (b*b*(b*b))+succ m)
    (decayClock q a b j H m)

/-- The Mellin precision `p = headPrecision r b`. -/
def widePoint (S q d a b j H m : PTm n) : PTm n := headPrecision (widePrecision S q d a b j H m) b

/-- The mesh `4·2^p` of the source. -/
def wideMesh (S q d a b j H m : PTm n) : PTm n := GammaEulerConstantName.mesh (widePoint S q d a b j H m)

end Programs

/-- **The twisted source on the wide strip**: twist `d`, modulus `q`, cutoff `E^b`, mesh `4·2^p`,
horizon `4·2^p·2^{4N}`. -/
def wideSource (S q d a b j H m : PTm 1) : SmoothingData where
  twist := d
  modulus := q
  cutoff := gridCutoff q b m
  mesh := wideMesh S q d a b j H m
  horizon := wideMesh S q d a b j H m*pw two (two*(two*gridCutoff q b m))

/-- **The grid on the wide strip**: offset `0` and grid clock `decayClock`. -/
def wideGrid (S q d a b j H m : PTm 1) : Grid where
  source := wideSource S q d a b j H m
  offset := zero
  gridClock := decayClock q a b j H m
  logClock := widePoint S q d a b j H m
  nearOrder := zero
  centerNeg := zero
  centerPos := zero
  barrierClock := zero
  kernelClock := zero
  kernelNumerator := zero
  kernelDenominator := one
  shiftNumerator := zero
  shiftDenominator := one

variable {Γ : List (Fm PTm 1)}

/-- **The concrete twisted Mellin identity on the strip `1 < Re s ≤ S`, against the Dirichlet
names.** Only the point and twist conditions remain. -/
theorem mellin_against_twisted_wide (S q d a b H j m : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (hσ : Γ ⊢[PRAAx] le a (S*b)) :
    let g := wideGrid S q d a b j H m
    let E := decayCutoff q b b m
    let r₀ := binaryLength (b*b*(b*b))+succ m
    let r := widePrecision S q d a b j H m
    let s := nameClock r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g (widePoint S q d a b j H m) (mellinPoint a b j (b*H) b) (b*b))
          (panels g (pw E b) (var 0)) (var 0)))
      (qmul I (qsub (qadd (characterNames q d s a b j (b*H)) (principalName q a b j H r₀))
        (twistedNames q d s a b j (b*H))))
      one (unit m) := by
  intro g E r₀ r s I
  let R := pointRadius a b j H
  have hE : Γ ⊢[PRAAx] le one E := unit_positive _
  have hpoint := point_ready (Γ := Γ) a b j H hb ha
  have zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset (var 0) ≐ zero := by
    rw [scalarAt_var]; exact .eqRefl _
  have hTN : Γ ⊢[PRAAx] le (pw E b) (scalarAt g.source.cutoff (var 0)) := by
    rw [scalarAt_var]; exact le_refl _
  have h := mellin_against_names_wide_scheduled (Γ := Γ) g (widePoint S q d a b j H m)
    (mellinPoint a b j (b*H) b) (b*b) S q d a b H j R b (var 0) m hq hd ho hc hb ha hσ (le_refl b)
    (radius_positive a b j H hb) (by simp only [scalarAt_var]; exact hpoint) zeroOffset
    (cover_of_cutoff g (pw E b) (var 0) zeroOffset (pw_one_le hE b) hTN)
    (by simp only [scalarAt_var]; exact .eqRefl _) (by simp only [scalarAt_var]; exact .eqRefl _)
    (by simp only [scalarAt_var]; exact .eqRefl _) (by simp only [scalarAt_var]; exact .eqRefl _)
    (by simp only [scalarAt_var]; exact .eqRefl _) (by simp only [scalarAt_var]; exact .eqRefl _)
    (by simp only [scalarAt_var]; exact .eqRefl _) (by simp only [scalarAt_var]; exact le_refl _)
    (by simp only [scalarAt_var]; exact .eqRefl _)
  simp only [scalarAt_var] at h
  exact h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightConcrete
