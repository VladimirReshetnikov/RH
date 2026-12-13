import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartMesh

/-!
# The caps of the two root lists of the unit chart contour test

The hypotheses `capsU`, `capsT` of `WeightedContourChartMesh.rh_of_meshed_chart_contour` ask for
terms `H`, `Q` with `capped J S U Ru H Q` and `capped J S U Rt H Q`: `H` bounds the height cap
`cap J S U r` and `Q` the scaled denominator `S·rawDen r` of every entry `r` of both lists. Both
are bounded universal statements over the entries, and `H`, `Q` are free, so the bounded sums of
the caps over the entries meet them:

* `capTotal J S U R = Σ_{i < length R} cap J S U (R_i)`, `denTotal S R = Σ_{i < length R} S·rawDen R_i`
  (`sumF` with the parameters packed by `pairT`);
* `cap_le_total`, `den_le_total`: each term is at most the sum (`term_le_sum`);
* `capped_total`: `capped J S U R (capTotal J S U R) (denTotal S R)`, unconditional;
* `capped_mono`: `capped` is monotone in `H` and `Q`;
* `listCap J S U Ru Rt = capTotal … Ru + capTotal … Rt`, `listDen S Ru Rt = denTotal S Ru + denTotal S Rt`
  and `capped_left`, `capped_right`: both lists are capped by them;
* `rh_of_root_capped_chart_contour`: `rh_of_meshed_chart_contour` with `H = listCap`,
  `Q = listDen` at the marks of the cut rectangle, and `capsU`, `capsT` removed.

The remaining hypotheses are unchanged; `RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartRootCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalL1 (rawDen subst_rawDen)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedPoleStripGeometry (cap)
open ContourCountRoots (capped)
open SideMarksLines (subst_realPositive subst_realNegative subst_imagPositive subst_imagNegative)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst RetainedPoleStripGeometry.cap [two]

/-- The body `cap J S U (R_i)` with `x = ⟨⟨J, S⟩, ⟨U, R⟩⟩`. -/
def capBody : PTm 2 :=
  cap (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (entry (sndT (sndT (var 1))) (var 0))

/-- The body `S·rawDen (R_i)` with `x = ⟨S, R⟩`. -/
def denBody : PTm 2 := fstT (var 1)*rawDen (entry (sndT (var 1)) (var 0))

/-- `Σ_{i < length R} cap J S U (R_i)`. -/
def capTotal (J S U R : PTm n) : PTm n :=
  ap2 (sumF capBody) (length R) (pairT (pairT J S) (pairT U R))

/-- `Σ_{i < length R} S·rawDen (R_i)`. -/
def denTotal (S R : PTm n) : PTm n := ap2 (sumF denBody) (length R) (pairT S R)

ipra_subst capTotal [subst_ap2]
ipra_subst denTotal [subst_ap2]

theorem cap_body_at (J S U R i : PTm n) :
    Γ ⊢[PRAAx] inst2 capBody i (pairT (pairT J S) (pairT U R)) ≐ cap J S U (entry R i) := by
  simp only [capBody, inst2, subst_cap, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (cap (var 0) (var 1) (var 2) (entry (var 3) (var 4)) : PTm 5)
    with [(congrFst (fst_pair _ _)).eqTrans (fst_pair _ _),
      (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _),
      (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _),
      (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _), .eqRefl i]

theorem den_body_at (S R i : PTm n) :
    Γ ⊢[PRAAx] inst2 denBody i (pairT S R) ≐ S*rawDen (entry R i) := by
  simp only [denBody, inst2, PTm.subst_mul, subst_rawDen, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr ((var 0)*rawDen (entry (var 1) (var 2)) : PTm 3)
    with [fst_pair _ _, snd_pair _ _, .eqRefl i]

/-- The cap of an entry is at most the sum of the caps. -/
theorem cap_le_total (J S U R i : PTm n) (h : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] le (cap J S U (entry R i)) (capTotal J S U R) := by
  have h1 : Γ ⊢[PRAAx] le (inst2 capBody i (pairT (pairT J S) (pairT U R))) (capTotal J S U R) :=
    term_le_sum capBody h
  ipra_eqSubst (le (var 0) (Syn.shift (capTotal J S U R))) using cap_body_at J S U R i, h1

/-- The scaled denominator of an entry is at most the sum. -/
theorem den_le_total (S R i : PTm n) (h : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] le (S*rawDen (entry R i)) (denTotal S R) := by
  have h1 : Γ ⊢[PRAAx] le (inst2 denBody i (pairT S R)) (denTotal S R) :=
    term_le_sum denBody h
  ipra_eqSubst (le (var 0) (Syn.shift (denTotal S R))) using den_body_at S R i, h1

/-- **Every list is capped by its sums.** -/
theorem capped_total (J S U R : PTm n) :
    Γ ⊢[PRAAx] capped J S U R (capTotal J S U R) (denTotal S R) := by
  unfold capped
  rw [show Syn.shift (capTotal J S U R) =
      capTotal (Syn.shift J) (Syn.shift S) (Syn.shift U) (Syn.shift R) from subst_capTotal _ J S U R,
    show Syn.shift (denTotal S R) = denTotal (Syn.shift S) (Syn.shift R) from subst_denTotal _ S R]
  exact .allI (.impI (.andI (cap_le_total _ _ _ _ _ Prf.hyp0) (den_le_total _ _ _ Prf.hyp0)))

/-- `capped` is monotone in the two caps. -/
theorem capped_mono (J S U R H Q H' Q' : PTm n) (hH : Γ ⊢[PRAAx] le H H')
    (hQ : Γ ⊢[PRAAx] le Q Q') (caps : Γ ⊢[PRAAx] capped J S U R H Q) :
    Γ ⊢[PRAAx] capped J S U R H' Q' :=
  .allI (.impI (have row := Prf.impE caps.allOpen.wk Prf.hyp0
    .andI (le_trans row.andE₁ (Order.shift_le hH).wk) (le_trans row.andE₂ (Order.shift_le hQ).wk)))

theorem le_add_self_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a+b) := by
  ipra_le sl (zero_le b)

theorem le_add_self_left (a b : PTm n) : Γ ⊢[PRAAx] le b (a+b) := by
  ipra_le sl (zero_le a)

/-- The common height cap of two lists. -/
abbrev listCap (J S U Ru Rt : PTm n) : PTm n := capTotal J S U Ru+capTotal J S U Rt

/-- The common denominator cap of two lists. -/
abbrev listDen (S Ru Rt : PTm n) : PTm n := denTotal S Ru+denTotal S Rt

theorem capped_left (J S U Ru Rt : PTm n) :
    Γ ⊢[PRAAx] capped J S U Ru (listCap J S U Ru Rt) (listDen S Ru Rt) :=
  capped_mono _ _ _ _ _ _ _ _ (le_add_self_right _ _) (le_add_self_right _ _) (capped_total _ _ _ _)

theorem capped_right (J S U Ru Rt : PTm n) :
    Γ ⊢[PRAAx] capped J S U Rt (listCap J S U Ru Rt) (listDen S Ru Rt) :=
  capped_mono _ _ _ _ _ _ _ _ (le_add_self_left _ _) (le_add_self_left _ _) (capped_total _ _ _ _)

#print axioms capped_left
#print axioms capped_right

section Contour
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open RetainedHorizontalContourGeometry (point centered rowCount)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRectangleRootSelection (crossingBit crossingCount)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRoots (capped)
open ContourJoinTwoLists (leftOn widthOn heightOn)
open WeightedContourCrossedRight (unitCrossed)
open RHEndpointUnit (cutoff unitContext)
open RHEndpoint (cutoff_ge)
open RHRootGuardExclusion (RootExclusion rh_of_root_exclusion)
open RHContourCount (count_ne_of_entry)
open RHContour (IsCutoff AtCutoffs unitJ unitRoot mesh)
open RHContourListsCut (marked_cut_rectangle)
open RHContourListsMarked (unitMarkS unitMarkL unitMarkU)
open WeightedContourTables (chartPoint chartOne weightTable polyTable)
open WeightedContourSides (chartAgreeH chartAgreeV)
open WeightedContourContradiction (reference_contour_contradiction)
open WeightedContourChartRH (rh_of_chart_contour)
open WeightedContourChartUnit (rh_of_unit_chart_contour)
open GaussianRationalL1 (raw_den_positive)
open WeightedContourChartCaps (rh_of_capped_chart_contour constantRadius residueRadius)
open FinitePolePilotChain (diskCap)
open WeightedContourRH (chartOrigin)
open WeightedContourChartBase (chartF baseRadius rh_of_based_chart_contour)
open QuarticTaylorCoefficientProgram (anchor)
open WeightedContourChartMesh (chartN poleMesh chartG rh_of_meshed_chart_contour)

/-- The height cap of the two lists at the marks of the cut rectangle. -/
abbrev chartH (Ru Rt : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  listCap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Ru y) (Rt y)

/-- The denominator cap of the two lists at the marks of the cut rectangle. -/
abbrev chartQ (Ru Rt : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  listDen (unitMarkS Ru Rt y) (Ru y) (Rt y)

/-- **`RiemannIPRA.RH` from the unit chart contour test with the caps of the lists fixed.** The
hypotheses of `WeightedContourChartMesh.rh_of_meshed_chart_contour` with `H = chartH`,
`Q = chartQ` (bounded sums over the entries); `capsU`, `capsT` are `capped_left`,
`capped_right`. -/
theorem rh_of_root_capped_chart_contour
    (Ru k Rt t z T Pw d Ld M e₂ ε D δ : PTm 1 → PTm 2)
    (K κ e₃ AK Aκ : PTm 1 → PTm 2)
    (hT : AtCutoffs fun y => le one (T y))
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
        zero)
    (rightU : AtCutoffs fun y => unitCrossed Ru Rt Ru y)
    (rightT : AtCutoffs fun y => unitCrossed Ru Rt Rt y)
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (capP : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le ((baseRadius (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y))+(widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y)))
    (hK : AtCutoffs fun y => bounded (K y) (AK y) one)
    (hκ : AtCutoffs fun y => bounded (κ y) (Aκ y) one)
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
          (num 16*(M y*((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))))))*T y)
      (e₂ y*((mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y))))))
    (payQ : AtCutoffs fun y => le
      ((heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*(one*(Aκ y+AK y)*(two*Ld y)+constantRadius (unitJ y) (AK y) (Aκ y)))))*T y)
      (e₃ y*((mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y))))))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_meshed_chart_contour Ru k Rt (chartH Ru Rt) (chartQ Ru Rt) t z T Pw d Ld M e₂ ε D δ K κ e₃ AK Aκ
    hT live same none rightU rightT (fun _ _ => capped_left _ _ _ _ _) (fun _ _ => capped_right _ _ _ _ _) hp hP hLd capP hhalf room hK hκ pay payQ hD bottom top right left perimeter budget

end Contour

#print axioms rh_of_root_capped_chart_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartRootCaps
