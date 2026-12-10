import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCut

/-!
# `RiemannIPRA.RH` from the contour pole test

`RHRootGuardExclusion.rh_of_root_exclusion` derives `[] ⊢ RiemannIPRA.RH` from the exclusion of a
crossed root of the principal split to the right of the cut, at the cutoffs `y = n` and `y = 2n`
(`n = t + 100`, `cutoff`), at the scale `n` and the modulus one. This module derives the two
exclusions from the contour pole test (`RHContourCount.entry_pole_contradiction`).

Notation. `IsCutoff y`: `y = n` or `y = 2n`. `unitRootContext y = rootContext unitContext n y 1` is
the context, over the variable `t` and the root index `i`, of a root `r = unitRoot y` of the
principal split with crossing bit one on the report rectangle and real part greater than
`1/2 + 1/(16 T)`. `AtCutoffs φ` says that the formula `φ y` is derivable in `unitRootContext y` for
both cutoffs `y`. All parameters of the pole test are functions `PTm 1 → PTm 2` of the cutoff
(terms over `t` and `i`). `unitJ y` is the chart anchor; `unitS y`, `unitX y`, `unitU y` are the
marks of the report rectangle `[X/S, 2] × [−U/S, U/S]`; `unitRoots y` is the root list of the
principal split; `unitCutS y`, `unitCutL y`, `unitCutU y` are the marks of the cut rectangle
`[1/2 + 1/(16 T), 2] × [−U/S, U/S]` (`RHContourCut`).

* `rh_of_contour_rectangle`: `[] ⊢ RiemannIPRA.RH` from the pole test on an arbitrary rectangle
  `[L/S, 2] × [−U/S, U/S]` with an arbitrary first list `Ru`, one entry of which is a point `r`
  strictly inside the rectangle.
* `rh_of_contour`: the report rectangle and `Ru = unitRoots y`. The root of the context is strictly
  inside (`root_interior`), so `crossingCount Ru ≥ 1`; `1 ≤ S`, `X ≤ 2S`, `U ≤ S (J + 1)` and
  `offSides` for `Ru` are proved.
* `rh_of_contour_cut`: the cut rectangle and an arbitrary first list `Ru` with an entry equal to
  the root of the context (`live`, `same`). `1 ≤ S'`, `L' ≤ 2S'`, `U' ≤ S' (J + 1)` and the
  position of the root are proved.

## Hypotheses (all explicit arguments, each at both cutoffs; nothing here is proved)

* the twist: `none : crossingCount J S L U Rt = 0` and `offT : offSides J S L U Rt` for the second
  list `Rt`: no entry of `Rt` in the closed rectangle;
* the first list: `capsU`; in `rh_of_contour_cut` also `live : k < length Ru`,
  `same : entry Ru k = r` and `offU : offSides J S L U Ru` (not known for the principal list on the
  cut rectangle: an entry may lie on the line `Re s = 1/2 + 1/(16 T)`); in
  `rh_of_contour_rectangle` also `1 ≤ S`, `U ≤ S · Rheight` and `inside`;
* the caps `capsT` and the costs `1 ≤ F`, `1 ≤ T`,
  `minDegree H Q (perimeterBound Rheight) 1 T ≤ N`, `minMesh N (perimeterBound Rheight) 1 T ≤ F`,
  `36 T ≤ F`, `30 T ≤ 2 ^ t` (`Rheight = J + 1` in `rh_of_contour`, `rh_of_contour_cut`);
* the window table `Pw`: `hP`, `hLd`, `cap` (the disk cap), `hc`, `hhalf`, `room`, `pay`;
* the node agreement (the input from the `L`-function side): `bottom`, `top`, `right`, `left`:
  `|(Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)) − Pw(z)| ≤ ε/D` at the nodes of the four sides on the
  joint mesh `A = jointMesh F Ru Rt`, with `1 ≤ D`;
* `perimeter : ε · 2 ((2S − L) + 2U) · T ≤ δ · D · S` and
  `budget : 5 · length Ru + 5 · length Rt + δ + e₂ < 6 T`.

## The model row at this point

In `rh_of_contour` the model that the window table `Pw` has to match at the nodes is

  `Σ_{i < length R} 1/(z − R_i) − Σ_{i < length Rt} 1/(z − Rt_i)`,   `R = unitRoots y`,

with `R` the root list of the split of the stored Taylor table of the principal function at the
modulus one only (`roots n y 1 = principalRoots 1 (reportJT 1 y) (reportLT n)`), in the chart
coordinate `z = s − anchor J`. The level tower (`RHLevelTowerChain.towerLevel = 18480`) moves the
analytic input to a modulus divisible by `18480`, where the transform of the continuation involves
all characters of that modulus. A window table matching the model above is therefore not what that
side delivers. The generalisation needed is a first list `Ru` that is the concatenation of the
split root lists of all untwisted characters (and `Rt` that of the twisted ones). The statements
`rh_of_contour_rectangle` and `rh_of_contour_cut` allow it: they take an arbitrary `Ru` and need
one index `k < length Ru` whose entry is the root. For a concatenation,
`RHContourAppend.entry_append_left`, `entry_append_right` give `live` and `same` from the principal
list being one of the parts, and `RHContourAppend.count_append` shows that the count of a
concatenation is the sum of the counts (so it is at least the principal count). Not done: the
concatenated lists themselves, `offSides` and `capped` for them, and the node agreement for them.
On the report rectangle the hypothesis `none` asks that `Rt` has no entry with real part between
`X/S ≥ 1/4` and `2`, which includes the critical line; on the cut rectangle it asks this only to
the right of `1/2 + 1/(16 T)`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContour

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (centered rowCount)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRoots (offSides capped)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn)
open ContourJoinAgreement (pointwiseH pointwiseV)
open RHEndpointUnit (cutoff unitContext)
open RHEndpoint (cutoff_ge)
open RHRootGuardExclusion (rootContext RootExclusion rh_of_root_exclusion)
open RHContourCount (entry_pole_contradiction)
open RHContourExclusion (anchorJ meshS leftX heightU rootList theRoot reportMesh
  exclusion_of_contour)
open RHContourCut (cutS cutL cutU cut_rectangle)
open scoped Fm

/-! ### The two cutoffs -/

/-- The two cutoffs `n` and `2n` of the endpoint (`n = t + 100`). -/
def IsCutoff (y : PTm 1) : Prop := y = cutoff ∨ y = two*cutoff

/-- The context of a crossed root to the right of the cut, at the cutoff `y`, the scale `n` and the
modulus one. -/
abbrev unitRootContext (y : PTm 1) : List (Fm PTm 2) := rootContext unitContext cutoff y one

/-- The formula `φ y` is derivable in the context of the root, at both cutoffs. -/
def AtCutoffs (φ : PTm 1 → Fm PTm 2) : Prop :=
  ∀ y, IsCutoff y → (unitRootContext y ⊢[PRAAx] φ y)

/-- `AtCutoffs` from the two derivations. -/
theorem at_cutoffs_of_pair {φ : PTm 1 → Fm PTm 2} (hN : unitRootContext cutoff ⊢[PRAAx] φ cutoff)
    (h2N : unitRootContext (two*cutoff) ⊢[PRAAx] φ (two*cutoff)) : AtCutoffs φ := by
  rintro y (rfl | rfl)
  · exact hN
  · exact h2N

/-- The chart anchor at the cutoff `y`. -/
abbrev unitJ (y : PTm 1) : PTm 2 := anchorJ y one

/-- The mesh denominator, the left mark and the height mark of the report rectangle. -/
abbrev unitS (y : PTm 1) : PTm 2 := meshS cutoff y one
abbrev unitX (y : PTm 1) : PTm 2 := leftX cutoff y one
abbrev unitU (y : PTm 1) : PTm 2 := heightU cutoff y one

/-- The root list of the principal split and the root of the context. -/
abbrev unitRoots (y : PTm 1) : PTm 2 := rootList cutoff y one
abbrev unitRoot (y : PTm 1) : PTm 2 := theRoot cutoff y one

/-- The mesh denominator, the left numerator and the height numerator of the cut rectangle. -/
abbrev unitCutS (y : PTm 1) : PTm 2 := cutS cutoff y one
abbrev unitCutL (y : PTm 1) : PTm 2 := cutL cutoff y one
abbrev unitCutU (y : PTm 1) : PTm 2 := cutU cutoff y one

/-- The joint mesh of the two lists at the cutoff `y`. -/
abbrev mesh (F Ru Rt : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 := jointMesh (F y) (Ru y) (Rt y)

/-! ### An arbitrary rectangle and an arbitrary first list -/

/-- **`RiemannIPRA.RH` from the contour pole test on a rectangle.** At both cutoffs, in the context
of a crossed root to the right of the cut: a list `Ru` with an entry `r` strictly inside the
rectangle `[L/S, 2] × [−U/S, U/S]`, a list `Rt` with no entry in the closed rectangle, and a
window table `Pw` that agrees with `Σ_u 1/(z − r) − Σ_t 1/(z − r)` at the nodes of the contour. -/
theorem rh_of_contour_rectangle
    (S L U Rheight Ru k r Rt F H Q N t z T Pw d Ld M K e₂ ε D δ : PTm 1 → PTm 2)
    (hS : AtCutoffs fun y => le one (S y))
    (hU : AtCutoffs fun y => le (U y) (S y*Rheight y))
    (hF : AtCutoffs fun y => le one (F y)) (hT : AtCutoffs fun y => le one (T y))
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ r y)
    (inside : AtCutoffs fun y => strictInterior (unitJ y) (S y) (L y) (U y) (r y))
    (none : AtCutoffs fun y => crossingCount (unitJ y) (S y) (L y) (U y) (Rt y) ≐ zero)
    (offU : AtCutoffs fun y => offSides (unitJ y) (S y) (L y) (U y) (Ru y))
    (offT : AtCutoffs fun y => offSides (unitJ y) (S y) (L y) (U y) (Rt y))
    (capsU : AtCutoffs fun y => capped (unitJ y) (S y) (U y) (Ru y) (H y) (Q y))
    (capsT : AtCutoffs fun y => capped (unitJ y) (S y) (U y) (Rt y) (H y) (Q y))
    (hN : AtCutoffs fun y =>
      le (minDegree (H y) (Q y) (perimeterBound (Rheight y)) one (T y)) (N y))
    (hM : AtCutoffs fun y => le (minMesh (N y) (perimeterBound (Rheight y)) one (T y)) (F y))
    (hm : AtCutoffs fun y => le (num 36*T y) (F y))
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (cap : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hc : AtCutoffs fun y => bounded (centered (unitJ y) (leftOn (mesh F Ru Rt y) (L y))
      (mesh F Ru Rt y*S y) zero (mesh F Ru Rt y*U y)) (K y) (mesh F Ru Rt y*S y))
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh F Ru Rt y*S y)))
    (room : AtCutoffs fun y =>
      le (K y+(widthOn (mesh F Ru Rt y) (S y) (L y)+heightOn (mesh F Ru Rt y) (U y)))
        (Ld y*(mesh F Ru Rt y*S y)))
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (U y)*(widthOn (mesh F Ru Rt y) (S y) (L y)*(num 16*M y)))*T y)
      (e₂ y*((mesh F Ru Rt y*S y)*((Ld y*(mesh F Ru Rt y*S y))*(Ld y*(mesh F Ru Rt y*S y))))))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      pointwiseH (unitJ y) (mesh F Ru Rt y*S y) (mesh F Ru Rt y*U y) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (L y)) zero (widthOn (mesh F Ru Rt y) (S y) (L y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      pointwiseH (unitJ y) (mesh F Ru Rt y*S y) (mesh F Ru Rt y*U y) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (L y)) (zero+heightOn (mesh F Ru Rt y) (U y))
        (widthOn (mesh F Ru Rt y) (S y) (L y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      pointwiseV (unitJ y) (mesh F Ru Rt y*S y) (mesh F Ru Rt y*U y) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (L y)+widthOn (mesh F Ru Rt y) (S y) (L y))
        (heightOn (mesh F Ru Rt y) (U y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      pointwiseV (unitJ y) (mesh F Ru Rt y*S y) (mesh F Ru Rt y*U y) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (L y)) (heightOn (mesh F Ru Rt y) (U y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le ((ε y*(two*(rowCount (S y) (L y)+two*U y)))*T y) (δ y*(D y*S y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+e₂ y) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have excl : ∀ y, IsCutoff y → RootExclusion unitContext cutoff y one := fun y hy =>
    entry_pole_contradiction (unitJ y) (S y) (L y) (U y) (Rheight y) (Ru y) (Rt y) (k y) (r y)
      (F y) (H y) (Q y) (N y) (t y) (z y) (T y) (Pw y) (d y) (Ld y) (M y) (K y) (e₂ y) (ε y) (D y)
      (δ y) Fm.bot (hS y hy) (hU y hy) (hF y hy) (hT y hy) (live y hy) (same y hy) (inside y hy)
      (none y hy) (offU y hy) (offT y hy) (capsU y hy) (capsT y hy) (hN y hy) (hM y hy) (hm y hy)
      (hp y hy) (hP y hy) (hLd y hy) (cap y hy) (hc y hy) (hhalf y hy) (room y hy) (pay y hy)
      (hD y hy) (bottom y hy) (top y hy) (right y hy) (left y hy) (perimeter y hy) (budget y hy)
  exact rh_of_root_exclusion (excl _ (Or.inl rfl)) (excl _ (Or.inr rfl))

/-! ### The report rectangle and the principal root list -/

/-- The joint mesh of the principal root list and the second list at the cutoff `y`. -/
abbrev unitMesh (F Rt : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  reportMesh cutoff y one (F y) (Rt y)

/-- **`RiemannIPRA.RH` from the contour pole test on the report rectangle.** At both cutoffs, in
the context of a crossed root to the right of the cut: a list `Rt` with no entry in the closed
report rectangle, and a window table `Pw` that agrees with
`Σ_i 1/(z − R_i) − Σ_i 1/(z − Rt_i)` at the nodes of the contour, `R` the root list of the
principal split at the modulus one. -/
theorem rh_of_contour (Rt F H Q N t z T Pw d Ld M K e₂ ε D δ : PTm 1 → PTm 2)
    (hF : AtCutoffs fun y => le one (F y)) (hT : AtCutoffs fun y => le one (T y))
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitS y) (unitX y) (unitU y) (Rt y) ≐ zero)
    (offT : AtCutoffs fun y => offSides (unitJ y) (unitS y) (unitX y) (unitU y) (Rt y))
    (capsU : AtCutoffs fun y => capped (unitJ y) (unitS y) (unitU y) (unitRoots y) (H y) (Q y))
    (capsT : AtCutoffs fun y => capped (unitJ y) (unitS y) (unitU y) (Rt y) (H y) (Q y))
    (hN : AtCutoffs fun y =>
      le (minDegree (H y) (Q y) (perimeterBound (succ (unitJ y))) one (T y)) (N y))
    (hM : AtCutoffs fun y =>
      le (minMesh (N y) (perimeterBound (succ (unitJ y))) one (T y)) (F y))
    (hm : AtCutoffs fun y => le (num 36*T y) (F y))
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (cap : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hc : AtCutoffs fun y => bounded (centered (unitJ y) (leftOn (unitMesh F Rt y) (unitX y))
      (unitMesh F Rt y*unitS y) zero (unitMesh F Rt y*unitU y)) (K y) (unitMesh F Rt y*unitS y))
    (hhalf : AtCutoffs fun y => le two (Ld y*(unitMesh F Rt y*unitS y)))
    (room : AtCutoffs fun y =>
      le (K y+(widthOn (unitMesh F Rt y) (unitS y) (unitX y)+heightOn (unitMesh F Rt y) (unitU y)))
        (Ld y*(unitMesh F Rt y*unitS y)))
    (pay : AtCutoffs fun y => le
      ((heightOn (unitMesh F Rt y) (unitU y)*
        (widthOn (unitMesh F Rt y) (unitS y) (unitX y)*(num 16*M y)))*T y)
      (e₂ y*((unitMesh F Rt y*unitS y)*
        ((Ld y*(unitMesh F Rt y*unitS y))*(Ld y*(unitMesh F Rt y*unitS y))))))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      pointwiseH (unitJ y) (unitMesh F Rt y*unitS y) (unitMesh F Rt y*unitU y) (unitRoots y)
        (Rt y) (Pw y) (leftOn (unitMesh F Rt y) (unitX y)) zero
        (widthOn (unitMesh F Rt y) (unitS y) (unitX y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      pointwiseH (unitJ y) (unitMesh F Rt y*unitS y) (unitMesh F Rt y*unitU y) (unitRoots y)
        (Rt y) (Pw y) (leftOn (unitMesh F Rt y) (unitX y))
        (zero+heightOn (unitMesh F Rt y) (unitU y))
        (widthOn (unitMesh F Rt y) (unitS y) (unitX y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      pointwiseV (unitJ y) (unitMesh F Rt y*unitS y) (unitMesh F Rt y*unitU y) (unitRoots y)
        (Rt y) (Pw y) zero
        (leftOn (unitMesh F Rt y) (unitX y)+widthOn (unitMesh F Rt y) (unitS y) (unitX y))
        (heightOn (unitMesh F Rt y) (unitU y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      pointwiseV (unitJ y) (unitMesh F Rt y*unitS y) (unitMesh F Rt y*unitU y) (unitRoots y)
        (Rt y) (Pw y) zero (leftOn (unitMesh F Rt y) (unitX y))
        (heightOn (unitMesh F Rt y) (unitU y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le ((ε y*(two*(rowCount (unitS y) (unitX y)+two*unitU y)))*T y) (δ y*(D y*unitS y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (unitRoots y)+num 5*length (Rt y)+δ y+e₂ y) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have excl : ∀ y, IsCutoff y → RootExclusion unitContext cutoff y one := fun y hy =>
    exclusion_of_contour cutoff y one (Rt y) (F y) (H y) (Q y) (N y) (t y) (z y) (T y) (Pw y)
      (d y) (Ld y) (M y) (K y) (e₂ y) (ε y) (D y) (δ y) cutoff_ge (le_refl one) (hF y hy)
      (hT y hy) (none y hy) (offT y hy) (capsU y hy) (capsT y hy) (hN y hy) (hM y hy) (hm y hy)
      (hp y hy) (hP y hy) (hLd y hy) (cap y hy) (hc y hy) (hhalf y hy) (room y hy) (pay y hy)
      (hD y hy) (bottom y hy) (top y hy) (right y hy) (left y hy) (perimeter y hy) (budget y hy)
  exact rh_of_root_exclusion (excl _ (Or.inl rfl)) (excl _ (Or.inr rfl))

/-! ### The cut rectangle and an arbitrary first list -/

/-- **`RiemannIPRA.RH` from the contour pole test to the right of the cut.** At both cutoffs, in
the context of a crossed root to the right of the cut: a list `Ru` one entry of which is the root,
a list `Rt` with no entry in the closed rectangle `[1/2 + 1/(16 T), 2] × [−U/S, U/S]`, and a window
table `Pw` that agrees with `Σ_u 1/(z − r) − Σ_t 1/(z − r)` at the nodes of its contour. -/
theorem rh_of_contour_cut (Ru k Rt F H Q N t z T Pw d Ld M K e₂ ε D δ : PTm 1 → PTm 2)
    (hF : AtCutoffs fun y => le one (F y)) (hT : AtCutoffs fun y => le one (T y))
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitCutS y) (unitCutL y) (unitCutU y) (Rt y) ≐ zero)
    (offU : AtCutoffs fun y =>
      offSides (unitJ y) (unitCutS y) (unitCutL y) (unitCutU y) (Ru y))
    (offT : AtCutoffs fun y =>
      offSides (unitJ y) (unitCutS y) (unitCutL y) (unitCutU y) (Rt y))
    (capsU : AtCutoffs fun y => capped (unitJ y) (unitCutS y) (unitCutU y) (Ru y) (H y) (Q y))
    (capsT : AtCutoffs fun y => capped (unitJ y) (unitCutS y) (unitCutU y) (Rt y) (H y) (Q y))
    (hN : AtCutoffs fun y =>
      le (minDegree (H y) (Q y) (perimeterBound (succ (unitJ y))) one (T y)) (N y))
    (hM : AtCutoffs fun y =>
      le (minMesh (N y) (perimeterBound (succ (unitJ y))) one (T y)) (F y))
    (hm : AtCutoffs fun y => le (num 36*T y) (F y))
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (cap : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hc : AtCutoffs fun y => bounded (centered (unitJ y) (leftOn (mesh F Ru Rt y) (unitCutL y))
      (mesh F Ru Rt y*unitCutS y) zero (mesh F Ru Rt y*unitCutU y)) (K y)
      (mesh F Ru Rt y*unitCutS y))
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh F Ru Rt y*unitCutS y)))
    (room : AtCutoffs fun y =>
      le (K y+(widthOn (mesh F Ru Rt y) (unitCutS y) (unitCutL y)+
        heightOn (mesh F Ru Rt y) (unitCutU y))) (Ld y*(mesh F Ru Rt y*unitCutS y)))
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (unitCutU y)*
        (widthOn (mesh F Ru Rt y) (unitCutS y) (unitCutL y)*(num 16*M y)))*T y)
      (e₂ y*((mesh F Ru Rt y*unitCutS y)*
        ((Ld y*(mesh F Ru Rt y*unitCutS y))*(Ld y*(mesh F Ru Rt y*unitCutS y))))))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      pointwiseH (unitJ y) (mesh F Ru Rt y*unitCutS y) (mesh F Ru Rt y*unitCutU y) (Ru y) (Rt y)
        (Pw y) (leftOn (mesh F Ru Rt y) (unitCutL y)) zero
        (widthOn (mesh F Ru Rt y) (unitCutS y) (unitCutL y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      pointwiseH (unitJ y) (mesh F Ru Rt y*unitCutS y) (mesh F Ru Rt y*unitCutU y) (Ru y) (Rt y)
        (Pw y) (leftOn (mesh F Ru Rt y) (unitCutL y))
        (zero+heightOn (mesh F Ru Rt y) (unitCutU y))
        (widthOn (mesh F Ru Rt y) (unitCutS y) (unitCutL y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      pointwiseV (unitJ y) (mesh F Ru Rt y*unitCutS y) (mesh F Ru Rt y*unitCutU y) (Ru y) (Rt y)
        (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitCutL y)+widthOn (mesh F Ru Rt y) (unitCutS y) (unitCutL y))
        (heightOn (mesh F Ru Rt y) (unitCutU y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      pointwiseV (unitJ y) (mesh F Ru Rt y*unitCutS y) (mesh F Ru Rt y*unitCutU y) (Ru y) (Rt y)
        (Pw y) zero (leftOn (mesh F Ru Rt y) (unitCutL y))
        (heightOn (mesh F Ru Rt y) (unitCutU y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le ((ε y*(two*(rowCount (unitCutS y) (unitCutL y)+two*unitCutU y)))*T y)
        (δ y*(D y*unitCutS y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+e₂ y) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_contour_rectangle unitCutS unitCutL unitCutU (fun y => succ (unitJ y)) Ru k unitRoot Rt F H
    Q N t z T Pw d Ld M K e₂ ε D δ
    (fun y _ => (cut_rectangle cutoff y one cutoff_ge (le_refl one)).andE₁)
    (fun y _ => (cut_rectangle cutoff y one cutoff_ge (le_refl one)).andE₂.andE₁) hF hT live same
    (fun y _ => (cut_rectangle cutoff y one cutoff_ge (le_refl one)).andE₂.andE₂) none offU offT
    capsU capsT hN hM hm hp hP hLd cap hc hhalf room pay hD bottom top right left perimeter budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContour
