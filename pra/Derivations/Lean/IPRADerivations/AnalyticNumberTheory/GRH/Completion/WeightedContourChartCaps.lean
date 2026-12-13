import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartUnit

/-!
# Caps of the two tables and the residue bound in the unit chart

In the unit chart (`r0 = chartOrigin J`, `rb = half J`, `f = 1`;
`WeightedContourChartUnit.rh_of_unit_chart_contour`) the hypotheses `capW`, `capQ`, `hres`, `hDc` of
the reference contour test only bound explicit Gaussian rationals built from `J`, `K` and `κ`. They
are derived here from bounds of the two constants of the model:

* `real_point_bounded`: `|realPoint J x b| ≤ anchor J + 1` for `0 ≤ x ≤ b`, `1 ≤ b`, so in
  particular `origin_bounded` (`s = 0`) and `half_bounded` (`s = 1/2`).
* `unit_weight_cap`: the cap of `weightTable 1 r0` on `|w| ≤ R` (from
  `WeightedContourTables.weight_table_cap`, no hypothesis).
* `unit_slope_bounded`, `unit_constant_bounded`, `unit_poly_cap`: from `|K| ≤ AK`, `|κ| ≤ Aκ`,
  the coefficient bounds and the cap of `polyTable K rb κ 1 r0`
  (`WeightedContourTables.poly_table_cap`).
* `unit_residue_bounded`: `|residue K rb 1 r0| ≤ AK·(2B)(2B + 1)`, `B = anchor J + 1`.
* `rh_of_capped_chart_contour`: `rh_of_unit_chart_contour` with `Mw`, `M₃`, `Bc`, `Dc` set to these
  explicit caps and `capW`, `capQ`, `hres`, `hDc` replaced by the two bounds `hK : |K| ≤ AK`,
  `hκ : |κ| ≤ Aκ`.

The bounds are crude (radii by the triangle inequality); the remaining hypotheses of
`rh_of_unit_chart_contour`, in particular the node agreement and the payments, are unchanged and
`RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartCaps

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul ofGaussian_represents)
open GaussianRationalMetric (bounded qsub bounded_of_cleared)
open GaussianRationalReciprocal (qone qone_bounded bounded_difference_one)
open GaussianRationalPowerDifference (bounded_sum_one)
open ComplexLogarithmRemainder (code normSq eval_re_code eval_im_code)
open QuarticTaylorCoefficientProgram (anchor)
open FinitePolePilotChain (diskCap)
open WeightedContourTables (chartOne chartPole weightTable polyTable polySlope polyConstant
  bounded_product_unit weight_table_cap poly_table_cap)
open WeightedContourNode (residue)
open WeightedContourRH (chartOrigin)
open WeightedContourChartHalf (realPoint)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|x/b − anchor J| ≤ anchor J + 1` for `0 ≤ x ≤ b`. -/
theorem real_point_bounded (J x b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hx : Γ ⊢[PRAAx] le x b) :
    Γ ⊢[PRAAx] bounded (realPoint J x b) (succ (anchor J)) one := by
  refine bounded_of_cleared _ (code (⟨x,b*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)) b _ one hb
    (le_refl one) (ofGaussian_represents _ b hb) ?_
  have e : (𝔞 (normSq (code (⟨x,b*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n))) : Groth (Q Γ)) =
      (𝔞 x - 𝔞 b * 𝔞 (anchor J)) ^ 2 := by
    rw [ComplexLogarithmRemainder.normSq_eval, eval_re_code, eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    ring
  ipra_le (sl (zero_le b) + sl (zero_le x)) * (2 * sl (zero_le b) * sl (zero_le (anchor J)) + sl hx)
    with e

/-- `|chartOrigin J| ≤ anchor J + 1`. -/
theorem origin_bounded (J : PTm n) : Γ ⊢[PRAAx] bounded (chartOrigin J) (succ (anchor J)) one :=
  real_point_bounded J zero one (le_refl one) (zero_le one)

/-- `|half J| ≤ anchor J + 1`. -/
theorem half_bounded (J : PTm n) : Γ ⊢[PRAAx] bounded (WeightedContourChartHalf.half J) (succ (anchor J)) one :=
  real_point_bounded (Γ := Γ) J one two (by ipra_le 1) (by ipra_le 1)

/-- The cap of the weight table `s(s − 1)` (weight `f = 1`) in the chart of `centered`. -/
theorem unit_weight_cap (J R : PTm n) :
    Γ ⊢[PRAAx] diskCap (weightTable qone (chartOrigin J)) R one
      ((one*R+one*succ (anchor J))*(one*R+(succ (anchor J)+one))) one :=
  weight_table_cap qone (chartOrigin J) R one (succ (anchor J)) qone_bounded (origin_bounded J)

/-- `|polySlope K κ 1| ≤ Aκ + AK`. -/
theorem unit_slope_bounded (K κ AK Aκ : PTm n) (hK : Γ ⊢[PRAAx] bounded K AK one)
    (hκ : Γ ⊢[PRAAx] bounded κ Aκ one) :
    Γ ⊢[PRAAx] bounded (polySlope K κ qone) (one*(Aκ+AK)) one :=
  bounded_product_unit qone (qadd κ K) one (Aκ+AK) qone_bounded (bounded_sum_one hκ hK)

/-- The radius of the constant coefficient of the polynomial table in the unit chart. -/
abbrev constantRadius (J AK Aκ : PTm n) : PTm n :=
  one+one*(AK*(succ (anchor J)+(succ (anchor J)+(succ (anchor J)+one)))+Aκ*succ (anchor J))

/-- `|polyConstant K (half J) κ 1 (chartOrigin J)| ≤ constantRadius J AK Aκ`. -/
theorem unit_constant_bounded (J K κ AK Aκ : PTm n) (hK : Γ ⊢[PRAAx] bounded K AK one)
    (hκ : Γ ⊢[PRAAx] bounded κ Aκ one) :
    Γ ⊢[PRAAx] bounded (polyConstant K (WeightedContourChartHalf.half J) κ qone (chartOrigin J)) (constantRadius J AK Aκ)
      one := by
  have h0 := origin_bounded (Γ := Γ) J
  have h1 : Γ ⊢[PRAAx] bounded (chartOne (chartOrigin J)) (succ (anchor J)+one) one :=
    bounded_sum_one h0 qone_bounded
  have h2 := bounded_sum_one h0 h1
  have h3 := bounded_difference_one (half_bounded (Γ := Γ) J) h2
  have h4 := bounded_product_unit _ _ _ _ hK h3
  have h5 := bounded_product_unit _ _ _ _ hκ h0
  have h6 := bounded_difference_one h4 h5
  have h7 := bounded_product_unit _ _ _ _ qone_bounded h6
  exact bounded_sum_one qone_bounded h7

/-- The cap of the polynomial table in the unit chart on `|w| ≤ R`. -/
theorem unit_poly_cap (J K κ AK Aκ R : PTm n) (hK : Γ ⊢[PRAAx] bounded K AK one)
    (hκ : Γ ⊢[PRAAx] bounded κ Aκ one) :
    Γ ⊢[PRAAx] diskCap (polyTable K (WeightedContourChartHalf.half J) κ qone (chartOrigin J)) R one
      (one*(Aκ+AK)*R+constantRadius J AK Aκ) one :=
  poly_table_cap K (WeightedContourChartHalf.half J) κ qone (chartOrigin J) R _ _ (unit_slope_bounded K κ AK Aκ hK hκ)
    (unit_constant_bounded J K κ AK Aκ hK hκ)

/-- The radius of the residue `f·K·β(β − 1)` in the unit chart. -/
abbrev residueRadius (J AK : PTm n) : PTm n :=
  (one*AK)*((succ (anchor J)+succ (anchor J))*((succ (anchor J)+succ (anchor J))+one))

/-- `|residue K (half J) 1 (chartOrigin J)| ≤ residueRadius J AK`. -/
theorem unit_residue_bounded (J K AK : PTm n) (hK : Γ ⊢[PRAAx] bounded K AK one) :
    Γ ⊢[PRAAx] bounded (residue K (WeightedContourChartHalf.half J) qone (chartOrigin J)) (residueRadius J AK) one := by
  have hp : Γ ⊢[PRAAx] bounded (chartPole (chartOrigin J) (WeightedContourChartHalf.half J))
      (succ (anchor J)+succ (anchor J)) one :=
    bounded_difference_one (half_bounded J) (origin_bounded J)
  have hq := bounded_difference_one hp qone_bounded
  exact bounded_product_unit _ _ _ _ (bounded_product_unit _ _ _ _ qone_bounded hK)
    (bounded_product_unit _ _ _ _ hp hq)

#print axioms real_point_bounded
#print axioms unit_weight_cap
#print axioms unit_poly_cap
#print axioms unit_residue_bounded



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

/-- **`RiemannIPRA.RH` from the unit chart contour test with explicit caps.** The hypotheses of
`WeightedContourChartUnit.rh_of_unit_chart_contour` with `Mw`, `M₃`, `Bc`, `Dc` set to the caps of
`unit_weight_cap`, `unit_poly_cap`, `unit_residue_bounded` (and `Dc = 1`), so that `capW`, `capQ`,
`hres`, `hDc` are replaced by the bounds `hK`, `hκ` of the two constants of the model. -/
theorem rh_of_capped_chart_contour
    (Ru k Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ : PTm 1 → PTm 2)
    (K κ G e₃ AK Aκ : PTm 1 → PTm 2)
    (hF : AtCutoffs fun y => le one (F y)) (hT : AtCutoffs fun y => le one (T y))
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
      le (minMesh (N y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (F y))
    (hm : AtCutoffs fun y => le (num 36*T y) (F y))
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (capP : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hc : AtCutoffs fun y =>
      bounded (centered (unitJ y) (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (mesh F Ru Rt y*unitMarkS Ru Rt y) zero (mesh F Ru Rt y*unitMarkU Ru Rt y)) (Kb y)
        (mesh F Ru Rt y*unitMarkS Ru Rt y))
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le (Kb y+(widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y)))
    (hK : AtCutoffs fun y => bounded (K y) (AK y) one)
    (hκ : AtCutoffs fun y => bounded (κ y) (Aκ y) one)
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
          (num 16*(M y*((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))))))*T y)
      (e₂ y*((mesh F Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))))))
    (payQ : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*(one*(Aκ y+AK y)*(two*Ld y)+constantRadius (unitJ y) (AK y) (Aκ y)))))*T y)
      (e₃ y*((mesh F Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))))))
    (hFG : AtCutoffs fun y => F y ≐ G y*rawDen (WeightedContourChartHalf.half (unitJ y)))
    (hG : AtCutoffs fun y => le one (G y))
    (hMb : AtCutoffs fun y =>
      le (minMesh (minDegree (cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (WeightedContourChartHalf.half (unitJ y))) (unitMarkS Ru Rt y*rawDen (WeightedContourChartHalf.half (unitJ y))) (perimeterBound (succ (succ (unitJ y)))) (residueRadius (unitJ y) (AK y)) (T y)) (perimeterBound (succ (succ (unitJ y)))) (residueRadius (unitJ y) (AK y)) (T y)) (G y))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_unit_chart_contour Ru k Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ K κ G (fun y => (one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one))) (fun y => one*(Aκ y+AK y)*(two*Ld y)+constantRadius (unitJ y) (AK y) (Aκ y)) e₃ (fun y => residueRadius (unitJ y) (AK y)) (fun _ => one)
    hF hT live same none rightU rightT capsU capsT hN hM hm hp hP hLd capP hc hhalf room (fun y _ => unit_weight_cap (unitJ y) (two*Ld y)) (fun y hy => unit_poly_cap (unitJ y) (K y) (κ y) (AK y) (Aκ y) (two*Ld y) (hK y hy) (hκ y hy)) pay payQ hFG hG (fun _ _ => le_refl one) (fun y hy => unit_residue_bounded (unitJ y) (K y) (AK y) (hK y hy)) hMb hD bottom top right left perimeter budget

end Contour

#print axioms rh_of_capped_chart_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartCaps
