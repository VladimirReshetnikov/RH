import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartCaps

/-!
# The base point of the window in the unit chart

The hypothesis `hc` of the reference contour test bounds the base point of the window table, the
lower left corner `centered J (A·L') (A·S') 0 (A·U')` of the marked cut rectangle (`A` the joint
mesh), by `Kb/(A·S')`. Here `Kb` is computed:

* `centered_bounded`: `|centered J x S 0 tn| ≤ ((anchor J + 1)·S + tn)/S` for `x ≤ S`, `1 ≤ S`
  (real part `x/S − anchor J`, imaginary part `−tn/S`).
* `baseRadius A S U J = (anchor J + 1)·(A·S) + A·U`, and `chart_hc`: the bound `hc` with
  `Kb = baseRadius`, in the exclusion context, from `1 ≤ F` (so `1 ≤ A`) and `L' < S'`
  (`WeightedContourChartPositions.marked_left_lt_mesh`).
* `rh_of_based_chart_contour`: `WeightedContourChartCaps.rh_of_capped_chart_contour` with
  `Kb = baseRadius` and `hc` removed.

The remaining hypotheses are unchanged; `RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartBase

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open ComplexLogarithmRemainder (code normSq eval_re_code eval_im_code)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered)
open ContourJoinTwoLists (jointMesh leftOn)
open ContourJoinPoleTest (joint_mesh_positive)
open RHEndpointUnit (cutoff)
open RHEndpoint (cutoff_ge)
open RHContour (AtCutoffs unitJ mesh)
open RHContourListsMarked (unitMarkS unitMarkL unitMarkU)
open WeightedContourChartPositions (marked_left_positive marked_left_lt_mesh)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|x/S − anchor J − i·tn/S| ≤ ((anchor J + 1)·S + tn)/S` for `x ≤ S`. -/
theorem centered_bounded (J x S tn : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x S) :
    Γ ⊢[PRAAx] bounded (centered J x S zero tn) (succ (anchor J)*S+tn) S := by
  refine bounded_of_cleared _ (code (⟨x,S*anchor J⟩ : ZT n) (⟨zero,tn⟩ : ZT n)) S _ S hS hS
    (ofGaussian_represents _ S hS) ?_
  have e : (𝔞 (normSq (code (⟨x,S*anchor J⟩ : ZT n) (⟨zero,tn⟩ : ZT n))) : Groth (Q Γ)) =
      (𝔞 x - 𝔞 S * 𝔞 (anchor J)) ^ 2 + 𝔞 tn ^ 2 := by
    rw [ComplexLogarithmRemainder.normSq_eval, eval_re_code, eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    ring
  ipra_le sl (zero_le S) * sl (zero_le S) *
    ((sl (zero_le S) + sl (zero_le x)) * (2 * sl (zero_le S) * sl (zero_le (anchor J)) + sl hx) +
      2 * sl (zero_le S) * (sl (zero_le (anchor J)) + 1) * sl (zero_le tn)) with (-(𝔞 S) ^ 2) * e

/-- The radius `Kb` of the base point of the window. -/
abbrev baseRadius (A S U J : PTm n) : PTm n := succ (anchor J)*(A*S)+A*U

/-- The hypothesis `hc` of the reference contour test with `Kb = baseRadius`, at both cutoffs, from
`1 ≤ F`. -/
theorem chart_hc (F Ru Rt : PTm 1 → PTm 2) (hF : AtCutoffs fun y => le one (F y)) :
    AtCutoffs fun y =>
      bounded (centered (unitJ y) (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (mesh F Ru Rt y*unitMarkS Ru Rt y) zero (mesh F Ru Rt y*unitMarkU Ru Rt y))
        (baseRadius (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y))
        (mesh F Ru Rt y*unitMarkS Ru Rt y) := fun y hy =>
  have hA := joint_mesh_positive _ _ _ (hF y hy)
  have hL := marked_left_positive cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
  have hLS := marked_left_lt_mesh cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
  have hS : _ ⊢[PRAAx] le one (unitMarkS Ru Rt y) := by ipra_le sl hL + sl hLS + 1
  have hle : _ ⊢[PRAAx] le (unitMarkL Ru Rt y) (unitMarkS Ru Rt y) := by ipra_le sl hLS + 1
  centered_bounded _ _ _ _ (Common.one_le_mul _ _ hA hS) (mul_le_mul_left _ hle)

#print axioms centered_bounded
#print axioms chart_hc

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

/-- The mesh factor `F = G · rawDen rb` of the exterior pole `rb = half J`. -/
abbrev chartF (G : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  G y*rawDen (WeightedContourChartHalf.half (unitJ y))

/-- **`RiemannIPRA.RH` from the unit chart contour test with the mesh and the base point fixed.**
The hypotheses of `WeightedContourChartCaps.rh_of_capped_chart_contour` with `F = G · rawDen rb`
(`chartF`) and `Kb = baseRadius`; `hF` follows from `hG`, `hFG` holds by definition and `hc` is
`chart_hc`. -/
theorem rh_of_based_chart_contour
    (Ru k Rt H Q N t z T Pw d Ld M e₂ ε D δ : PTm 1 → PTm 2)
    (K κ G e₃ AK Aκ : PTm 1 → PTm 2)
    (hT : AtCutoffs fun y => le one (T y))
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
        zero)
    (rightU : AtCutoffs fun y => unitCrossed Ru Rt Ru y)
    (rightT : AtCutoffs fun y => unitCrossed Ru Rt Rt y)
    (capsU : AtCutoffs fun y =>
      capped (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Ru y) (H y) (Q y))
    (capsT : AtCutoffs fun y =>
      capped (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Rt y) (H y) (Q y))
    (hN : AtCutoffs fun y =>
      le (minDegree (H y) (Q y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (N y))
    (hM : AtCutoffs fun y =>
      le (minMesh (N y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (chartF G y))
    (hm : AtCutoffs fun y => le (num 36*T y) (chartF G y))
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (capP : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le ((baseRadius (mesh (chartF G) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y))+(widthOn (mesh (chartF G) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh (chartF G) Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y)))
    (hK : AtCutoffs fun y => bounded (K y) (AK y) one)
    (hκ : AtCutoffs fun y => bounded (κ y) (Aκ y) one)
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh (chartF G) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF G) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
          (num 16*(M y*((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))))))*T y)
      (e₂ y*((mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y))))))
    (payQ : AtCutoffs fun y => le
      ((heightOn (mesh (chartF G) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF G) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*(one*(Aκ y+AK y)*(two*Ld y)+constantRadius (unitJ y) (AK y) (Aκ y)))))*T y)
      (e₃ y*((mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y))))))
    (hG : AtCutoffs fun y => le one (G y))
    (hMb : AtCutoffs fun y =>
      le (minMesh (minDegree (cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (WeightedContourChartHalf.half (unitJ y))) (unitMarkS Ru Rt y*rawDen (WeightedContourChartHalf.half (unitJ y))) (perimeterBound (succ (succ (unitJ y)))) (residueRadius (unitJ y) (AK y)) (T y)) (perimeterBound (succ (succ (unitJ y)))) (residueRadius (unitJ y) (AK y)) (T y)) (G y))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF G) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF G) Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh (chartF G) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF G) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF G) Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh (chartF G) Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh (chartF G) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF G) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF G) Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh (chartF G) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF G) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF G) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF G) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF G) Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF G) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  have hFc : AtCutoffs fun y => le one (chartF G y) := fun y hy =>
    Common.one_le_mul _ _ (hG y hy) (raw_den_positive _)
  rh_of_capped_chart_contour Ru k Rt (chartF G) H Q N t z T Pw d Ld M (fun y => baseRadius (mesh (chartF G) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y)) e₂ ε D δ K κ G e₃ AK Aκ
    hFc hT live same none rightU rightT capsU capsT hN hM hm hp hP hLd capP (chart_hc (chartF G) Ru Rt hFc) hhalf room hK hκ pay payQ (fun _ _ => .eqRefl _) hG hMb hD bottom top right left perimeter budget

end Contour

#print axioms rh_of_based_chart_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartBase
