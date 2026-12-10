import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContour
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsCut

/-!
# `RiemannIPRA.RH` from the contour pole test on the marked cut rectangle

`RHContour.rh_of_contour_cut` derives `[] ⊢ RiemannIPRA.RH` from the inputs of the contour pole test
on the cut rectangle `[1/2 + 1/(16 T), 2] × [−U/S, U/S]`, for two lists `Ru`, `Rt`, and takes
`offSides` for both lists on that rectangle as hypotheses `offU`, `offT`. These are not available:
an entry of a list may lie on the line `Re s = 1/2 + 1/(16 T)` or on a horizontal side.

Here the rectangle is the marked cut rectangle of `RHContourListsCut` for the two lists, at the
scale `n = cutoff`, the modulus one and both cutoffs `y`: with `R = append (Ru y) (Rt y)`,
`M = length R`, `m = M + 2`, and `S₀ = unitCutS y`, `L₀ = unitCutL y`, `U₀ = unitCutU y` the marks
of the cut rectangle,

  `S' = unitMarkS Ru Rt y = S₀ · m`,
  `L' = unitMarkL Ru Rt y ∈ {L₀ m − (M + 1), …, L₀ m − 1}`,
  `U' = unitMarkU Ru Rt y ∈ {U₀ m, …, U₀ m + M}`.

The sides `L'`, `U'` are selected by bounded search so that no entry of `R` lies on them. The mesh
of the cut rectangle is refined by the factor `m` so that the `M + 1` candidates for the left side
lie strictly between the critical line and the cut: `1/2 < L'/S' < 1/2 + 1/(16 T)`
(`RHContourListsCut.marked_cut_left`).

* `rh_of_contour_marked`: `rh_of_contour_cut` on the marked rectangle, with `offU`, `offT`
  replaced by `rightU : offRight J Ru`, `rightT : offRight J Rt`. The geometry `1 ≤ S'`,
  `U' ≤ S' · (J + 2)`, the position of the root of the context strictly inside, and `offSides` for
  both lists are proved (`RHContourListsCut.marked_cut_rectangle`).

## Hypotheses (all explicit arguments, each at both cutoffs; nothing here is proved)

* `rightU`, `rightT`: no entry of `Ru`, `Rt` has real part exactly `2`;
* the twist `none : crossingCount J S' L' U' Rt = 0`: no entry of `Rt` in the closed marked
  rectangle. This is now asked on a rectangle slightly larger than the cut one: its left side is to
  the left of the cut by `i/(16 T · S · (M + 2))` for some `1 ≤ i ≤ M + 1` (it stays strictly to the
  right of `1/2`), and its half-height exceeds `U/S` by `j/(16 T · S · (M + 2))` for some
  `0 ≤ j ≤ M`;
* the first list: `live : k < length Ru`, `same : entry Ru k = r` (the root of the context);
* the caps `capsU`, `capsT` at the marked half-height `U'` (by
  `RHContourListsMarks.capped_of_marked` it suffices to have them at `U₀ m + M`); for a list that is
  itself a concatenation, `RHContourListsAppend.capped_append` gives them from the parts;
* the costs `1 ≤ F`, `1 ≤ T`, `minDegree H Q (perimeterBound (J + 2)) 1 T ≤ N`,
  `minMesh N (perimeterBound (J + 2)) 1 T ≤ F`, `36 T ≤ F`, `30 T ≤ 2 ^ t`. The height bound is
  `J + 2` here (it is `J + 1` in `rh_of_contour_cut`), because the marked half-height may exceed
  `S' · (J + 1)` by up to `M` units of the mesh;
* the window table `Pw`: `hP`, `hLd`, `cap`, `hc`, `hhalf`, `room`, `pay`, on the joint mesh
  `A = jointMesh F Ru Rt` of the marked rectangle;
* the node agreement `bottom`, `top`, `right`, `left` at the nodes of the four sides of the marked
  rectangle, with `1 ≤ D`;
* `perimeter : ε · 2 ((2S' − L') + 2U') · T ≤ δ · D · S'` and
  `budget : 5 · length Ru + 5 · length Rt + δ + e₂ < 6 T`.

Since the marked sides depend on the two lists (through the bounded searches), every hypothesis
stated on the marked rectangle is a statement about terms that contain the search terms
`leftMark`, `heightMark`; only their ranges above are known.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListsMarked

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (centered rowCount)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRoots (capped)
open ContourJoinTwoLists (leftOn widthOn heightOn)
open ContourJoinAgreement (pointwiseH pointwiseV)
open SideMarksOffSides (offRight)
open RHEndpointUnit (cutoff)
open RHEndpoint (cutoff_ge)
open RHContour (AtCutoffs unitJ unitRoot mesh rh_of_contour_rectangle)
open RHContourListsCut (markedS markedL markedU marked_cut_rectangle)
open scoped Fm

/-- The mesh denominator of the marked cut rectangle for the lists `Ru`, `Rt` at the cutoff `y`. -/
abbrev unitMarkS (Ru Rt : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  markedS cutoff y one (Ru y) (Rt y)

/-- The left numerator of the marked cut rectangle. -/
abbrev unitMarkL (Ru Rt : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  markedL cutoff y one (Ru y) (Rt y)

/-- The height numerator of the marked cut rectangle. -/
abbrev unitMarkU (Ru Rt : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  markedU cutoff y one (Ru y) (Rt y)

/-- **`RiemannIPRA.RH` from the contour pole test on the marked cut rectangle.** At both cutoffs,
in the context of a crossed root to the right of the cut: a list `Ru` one entry of which is the
root, a list `Rt` with no entry in the closed marked rectangle, no entry of either list with real
part `2`, and a window table `Pw` that agrees with `Σ_u 1/(z − r) − Σ_t 1/(z − r)` at the nodes of
the contour of the marked rectangle. -/
theorem rh_of_contour_marked (Ru k Rt F H Q N t z T Pw d Ld M K e₂ ε D δ : PTm 1 → PTm 2)
    (hF : AtCutoffs fun y => le one (F y)) (hT : AtCutoffs fun y => le one (T y))
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
        zero)
    (rightU : AtCutoffs fun y => offRight (unitJ y) (Ru y))
    (rightT : AtCutoffs fun y => offRight (unitJ y) (Rt y))
    (capsU : AtCutoffs fun y =>
      capped (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Ru y) (H y) (Q y))
    (capsT : AtCutoffs fun y =>
      capped (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Rt y) (H y) (Q y))
    (hN : AtCutoffs fun y =>
      le (minDegree (H y) (Q y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (N y))
    (hM : AtCutoffs fun y =>
      le (minMesh (N y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (F y))
    (hm : AtCutoffs fun y => le (num 36*T y) (F y))
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (cap : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hc : AtCutoffs fun y =>
      bounded (centered (unitJ y) (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (mesh F Ru Rt y*unitMarkS Ru Rt y) zero (mesh F Ru Rt y*unitMarkU Ru Rt y)) (K y)
        (mesh F Ru Rt y*unitMarkS Ru Rt y))
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le (K y+(widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y)))
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*M y)))*T y)
      (e₂ y*((mesh F Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))))))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      pointwiseH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (Ru y) (Rt y) (Pw y) (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      pointwiseH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (Ru y) (Rt y) (Pw y) (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      pointwiseV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      pointwiseV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (Ru y) (Rt y) (Pw y) zero (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le ((ε y*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+two*unitMarkU Ru Rt y)))*T y)
        (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+e₂ y) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_contour_rectangle (unitMarkS Ru Rt) (unitMarkL Ru Rt) (unitMarkU Ru Rt)
    (fun y => succ (succ (unitJ y))) Ru k unitRoot Rt F H Q N t z T Pw d Ld M K e₂ ε D δ
    (fun y hy => (marked_cut_rectangle cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
      (rightU y hy) (rightT y hy)).andE₁)
    (fun y hy => (marked_cut_rectangle cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
      (rightU y hy) (rightT y hy)).andE₂.andE₂.andE₁) hF hT live same
    (fun y hy => (marked_cut_rectangle cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
      (rightU y hy) (rightT y hy)).andE₂.andE₂.andE₂.andE₁) none
    (fun y hy => (marked_cut_rectangle cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
      (rightU y hy) (rightT y hy)).andE₂.andE₂.andE₂.andE₂.andE₁)
    (fun y hy => (marked_cut_rectangle cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
      (rightU y hy) (rightT y hy)).andE₂.andE₂.andE₂.andE₂.andE₂)
    capsU capsT hN hM hm hp hP hLd cap hc hhalf room pay hD bottom top right left perimeter budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListsMarked
