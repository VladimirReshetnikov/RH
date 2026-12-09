import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleFeasible
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridCover

/-!
# A concrete grid and twisted source for the scheduled twisted Mellin identity

`DecayScheduleFeasible.mellin_against_twisted_decay_scheduled` takes a grid `g`, Mellin data `pM zM BM`
and a radius `R`, and asks besides the point, level and twist conditions for: the four point
conditions `hpoint` and `hR`, the zero offset and the covering of the panels, the grid clock `hv`, the
matching `hP hZ hB twist modulus mesh cutoff` and the horizon `hCheb`. This module builds the grid from
the schedule so that all of these hold, and states the identity with only the point, level and twist
hypotheses left.

The construction works with one free variable: the parameters `q d J a b H j m` are terms of `PTm 1`
(programs of the variable `x = var 0`, which can pack any data), the grid fields are programs of the
same variable, and `scalarAt t (var 0) = t` (`scalarAt_var`). The choices:

* `W = b` (so `hWb` is `b ≤ b`), `R = pointRadius a b j H = a + j + bH + 2b`, `B = b²`;
* `E = decayCutoff q b b m`, the source cutoff `N = gridCutoff = E^b`;
* the grid clock `decayClock = gridLevel E N (decayLog q b b m) (quadratureCost R B N)`;
* the precision `decayPrecision = decayPrecisionLevel q d b E b (m+1) r₀ decayClock`,
  `r₀ = bl(b⁴) + m + 1`, the Mellin precision `pM = headPrecision decayPrecision b`;
* `decaySource`: twist `d`, modulus `q`, cutoff `N`, mesh `M = 4·2^{pM}`
  (`GammaEulerConstantName.mesh`), horizon `M·2^{4N}`;
* `decayGrid`: the source above, offset `0`, grid clock `decayClock` (the remaining fields do not enter
  the quadrature `Q_d = Σ_{i < panels} nodeBody`; they are set to `0`, the log clock to `pM` and the
  denominators to `1`).

Results:

* `scalarAt_var`: `scalarAt t (var 0) = t`.
* `mellin_against_twisted_concrete`: for `1 ≤ q`, `d` an odd prime prime to `q`, `1 ≤ b < a ≤ 3b`,
  `j ≤ 2bH`, `H ≤ J + 8`,

      dist((count q + 1)·Q_d, I·(Σ_o −P_o'/P_o(s) + principalName − Σ_o −P_{e_o}'/P_{e_o}(s))) ≤ 2^{-m}

  on `decayGrid`, at `s = a/b + i(j − bH)/b`, `I = 1/(s(s−1))`.

Not proved here (explicit hypotheses of `mellin_against_twisted_concrete`): the point, level and twist
conditions `hq`, `hd`, `ho`, `hc`, `hb`, `ha`, `h3`, `hj`, `hH`. That they can hold together is
`DecayGridExample`. Nothing here says that the twisted source has a nonzero prime row below its cutoff
(the identity holds whether or not it has one); at the point of `DecayGridExample` it has one
(`DecayGridMass.mass_positive_example`), unlike the sources forced empty by `TwistGridObstruction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridConcrete

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open DecayGridCover (cover_of_cutoff)
open DecayGridPoint (pointRadius point_ready radius_positive)
open DecayScheduleFeasible (decayCutoff decayLog mellin_against_twisted_decay_scheduled)
open DecayScheduleHarmonic (gridLevel)
open DecayScheduleSmall (quadratureCost decayPrecisionLevel)
open MellinBridgePower (mellinPoint atomFactor)
open MellinTwistModel (twistedCharacterSum)
open MellinTwistPrincipal (principalName)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open QuadraticRightBoxGrid (centeredVertex)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headPrecision)
open TwistScheduleSmall (twistStage)

/-- At the free variable itself, `scalarAt` is the identity. -/
theorem scalarAt_var (t : PTm 1) : scalarAt t (var 0 : PTm 1) = t := by
  have e : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by funext i; fin_cases i; rfl
  show Syn.subst (fun _ => (var 0 : PTm 1)) t = t
  rw [e]; exact Syn.subst_id t

section Programs

variable {n : ℕ}

/-- The source cutoff `N = E^b`, `E = decayCutoff q b b m`. -/
def gridCutoff (q b m : PTm n) : PTm n := pw (decayCutoff q b b m) b

/-- The grid clock: the grid level of `E`, `N`, `l = decayLog q b b m` and the quadrature cost at the
radius `pointRadius a b j H` and `B = b²`. -/
def decayClock (q a b j H m : PTm n) : PTm n :=
  gridLevel (decayCutoff q b b m) (gridCutoff q b m) (decayLog q b b m)
    (quadratureCost (pointRadius a b j H) (b*b) (gridCutoff q b m))

/-- The requested precision: the decayed level at the grid clock. -/
def decayPrecision (q d a b j H m : PTm n) : PTm n :=
  decayPrecisionLevel q d b (decayCutoff q b b m) b (succ m) (binaryLength (b*b*(b*b))+succ m)
    (decayClock q a b j H m)

/-- The Mellin precision `p = headPrecision r b`. -/
def decayPoint (q d a b j H m : PTm n) : PTm n := headPrecision (decayPrecision q d a b j H m) b

/-- The mesh `4·2^p` of the source. -/
def decayMesh (q d a b j H m : PTm n) : PTm n := GammaEulerConstantName.mesh (decayPoint q d a b j H m)

end Programs

/-- **The twisted source of the schedule**: twist `d`, modulus `q`, cutoff `E^b`, mesh `4·2^p`, horizon
`4·2^p·2^{4N}`. -/
def decaySource (q d a b j H m : PTm 1) : SmoothingData where
  twist := d
  modulus := q
  cutoff := gridCutoff q b m
  mesh := decayMesh q d a b j H m
  horizon := decayMesh q d a b j H m*pw two (two*(two*gridCutoff q b m))

/-- **The grid of the schedule**: offset `0` and grid clock `decayClock`. -/
def decayGrid (q d a b j H m : PTm 1) : Grid where
  source := decaySource q d a b j H m
  offset := zero
  gridClock := decayClock q a b j H m
  logClock := decayPoint q d a b j H m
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

/-- **The scheduled twisted Mellin identity on the concrete grid.** Only the point, level and twist
conditions remain. -/
theorem mellin_against_twisted_concrete (q d J a b H j m : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let g := decayGrid q d a b j H m
    let E := decayCutoff q b b m
    let r₀ := binaryLength (b*b*(b*b))+succ m
    let r := decayPrecision q d a b j H m
    let k := twistStage r q d J b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g (decayPoint q d a b j H m) (mellinPoint a b j (b*H) b) (b*b))
          (panels g (pw E b) (var 0)) (var 0)))
      (qmul I (qsub (qadd (characterSum q J k z) (principalName q a b j H r₀)) (twistedCharacterSum q d J k z)))
      one (unit m) := by
  intro g E r₀ r k I z
  let R := pointRadius a b j H
  have hE : Γ ⊢[PRAAx] le one E := unit_positive _
  have hpoint := point_ready (Γ := Γ) a b j H hb ha
  have zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset (var 0) ≐ zero := by
    rw [scalarAt_var]; exact .eqRefl _
  have hTN : Γ ⊢[PRAAx] le (pw E b) (scalarAt g.source.cutoff (var 0)) := by
    rw [scalarAt_var]; exact le_refl _
  have h := mellin_against_twisted_decay_scheduled (Γ := Γ) g (decayPoint q d a b j H m)
    (mellinPoint a b j (b*H) b) (b*b) q d J a b H j R b (var 0) m hq hd ho hc hb ha h3 hj hH (le_refl b)
    (radius_positive a b j H hb) (by simp only [scalarAt_var]; exact hpoint) zeroOffset
    (cover_of_cutoff g (pw E b) (var 0) zeroOffset (pw_one_le hE b) hTN)
    (by simp only [scalarAt_var]; exact .eqRefl _) (by simp only [scalarAt_var]; exact .eqRefl _)
    (by simp only [scalarAt_var]; exact .eqRefl _) (by simp only [scalarAt_var]; exact .eqRefl _)
    (by simp only [scalarAt_var]; exact .eqRefl _) (by simp only [scalarAt_var]; exact .eqRefl _)
    (by simp only [scalarAt_var]; exact .eqRefl _) (by simp only [scalarAt_var]; exact le_refl _)
    (by simp only [scalarAt_var]; exact .eqRefl _)
  simp only [scalarAt_var] at h
  exact h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridConcrete
