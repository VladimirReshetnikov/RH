import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferNear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelChangeSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalNonzeroOrdinateUpper

/-!
# The position of a canonical point of the enlarged rectangle right of the lowered cut

Coordinates of `CutTransferNear`. A canonical Gaussian rational `ρ` in the chart anchored at `J`
(the point `s = ρ + A`, `A = anchor J`) has `D = rawDen ρ`, `P = realPositive J ρ`,
`N = realNegative ρ`, `P′ = imagPositive ρ`, `N′ = imagNegative ρ`:
`Re s = (P − N)/D`, `Im s = (P′ − N′)/D`. Put `H = J + 8`, `x = rootAbscissa J ρ = P − N`,
`v = rightVertexRow H ρ = D·H + P′ − N′`.

`CutTransferCut.highCut J T S X U R′ a G` reads, for an entry `ρ` of `R′`, the cleared inequalities

    `G·P ≤ G·(2D + N) + a·D`                       (`Re ρ ≤ 2 + a/G`),
    `G·S·P′ ≤ G·(U·D + S·N′) + S·a·D`              (`Im ρ ≤ U/S + a/G`),
    `G·S·N′ ≤ G·(U·D + S·P′) + S·a·D`              (`Im ρ ≥ −U/S − a/G`),

and concludes `Re ρ ≤ 1/2 + 1/(16T) − a/G`; its negation is

    `(8T+1)·G·D + 16T·G·N < 16T·(G·P + a·D)`       (`Re ρ > 1/2 + 1/(16T) − a/G`).

## Results

* `canonical_vertex`: a canonical `ρ` with `N ≤ P` (`Re s ≥ 0`) and `N′ ≤ D·H + P′`
  (`Im s ≥ −H`) IS the vertex `centeredVertex J D H x v`. (`RetainedPrincipalMarkedCut.
  grid_root_represents` proves this under `strictInterior`, which contains `Re s < 2`; here the
  two inequalities that the proof uses are the hypotheses.)
* `region_coordinates`: under `1 ≤ G`, `1 ≤ T`, `1 ≤ S`, `U ≤ S·(J+1)` and `16·T·a ≤ G`
  (`a/G ≤ 1/(16T)`: the lowered cut is not left of `1/2`), the four cleared inequalities give

      `D + 2N ≤ 2P`,  `P ≤ 3D + N`,  `N′ ≤ D·H + P′`,  `P′ ≤ D·H + N′`

  (`1/2 ≤ Re s ≤ 3`, `|Im s| ≤ J + 8`).
* `vertex_coordinates`: from `D + 2N ≤ 2P`, `P ≤ 4D + N` and the two heights:
  `centeredVertex J D H x v ≐ ρ`, `D ≤ 2x`, `x ≤ 4D`, `v ≤ 2·D·H`.
* `point_bounds` (**the three bounds on the point**): hence

      `|ρ| ≤ A − 1/4`,   `rawDen ρ ≤ 2·realNumerator A ρ` (`Re s ≥ 1/2`),   `|s| ≤ A`,

  the hypotheses `hrad`, `hhalf`, `hs` of `StageClosenessPoint.point_closeness` and of
  `HighStageRootsLevel` (`centered_vertex_quarter_gap_extended` for the first, the bound of the
  coordinate `x/D + i·(v − D·H)/D` by `4 + H ≤ A` for the third).
* `enlarged_point_bounds`: `point_bounds` from the cleared inequalities of `highCut`.

All terms are arbitrary. Not proved here: nothing about a table or a split.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsRegion

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code re eval_re_code eval_im_code)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalHorner (canonical canonical_pair canonical_unique represents represents_congr
  qadd)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRootAlgebra (equal equal_of_values equal_symm)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalRawWeightDefect (chart_coordinate)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap_extended)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedRightCrossingSeparation (rightVertexRow)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open RHLevelChangeSmall (height_le_anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A canonical point is a vertex at its own denominator -/

/-- **The readback of a canonical point.** If `N ≤ P` and `N′ ≤ D·H + P′`, then `ρ` is the vertex
`centeredVertex J D H (P − N) (D·H + P′ − N′)`. -/
theorem canonical_vertex (J H r : PTm n) (hc : Γ ⊢[PRAAx] canonical r)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r))
    (height : Γ ⊢[PRAAx] le (imagNegative r) (rawDen r*H+imagPositive r)) :
    Γ ⊢[PRAAx] centeredVertex J (rawDen r) H (rootAbscissa J r) (rightVertexRow H r) ≐ r := by
  let d := rawDen r
  let x := rootAbscissa J r
  let p := imagPositive r
  let b := imagNegative r
  let v := rightVertexRow H r
  let A := code (⟨x,d*anchor J⟩ : ZT n) (⟨p,b⟩ : ZT n)
  let B := rawGaussian r
  let w := centeredVertex J d H x v
  have hd := raw_den_positive (Γ := Γ) r
  have e : Γ ⊢[PRAAx] equal A B := by
    apply equal_of_values
    · dsimp only [A,B,d]
      rw [eval_re_code]
      simp only [ZT.toZ]
      have ex := natEq (eq_add_of_le order)
      change Groth.ι (Q.mk Γ (realPositive J r)) =
        Groth.ι (Q.mk Γ (realNegative r+x)) at ex
      simp only [realPositive,realNegative,Q.mk_add,Q.mk_mul,map_add,map_mul] at ex
      ipra_simps
      linear_combination -ex
    · dsimp only [A,B,p,b,imagPositive,imagNegative]
      rw [eval_im_code]
  have ey : Γ ⊢[PRAAx] d*H+p ≐ b+v := eq_add_of_le height
  have ev : Γ ⊢[PRAAx] equal (vertexNumerator J d H x v) A := by
    apply equal_of_values
    · simp only [A,vertexNumerator,eval_re_code]
    · simp only [A,vertexNumerator,eval_im_code]
      simp only [ZT.toZ]
      have h := natEq ey
      ipra_simps
      linear_combination -h
  have repA : Γ ⊢[PRAAx] represents r A d :=
    represents_congr (.eqRefl _) (equal_symm e) (.eqRefl _) (raw_represents r)
  have repV : Γ ⊢[PRAAx] represents r (vertexNumerator J d H x v) d :=
    represents_congr (.eqRefl _) (equal_symm ev) (.eqRefl _) repA
  have canon : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hd) (normalize_well_formed _ _ hd)
  exact canonical_unique w r (vertexNumerator J d H x v) d canon hc hd
    (centered_vertex_represents J d H x v hd) repV

/-! ### The bounds of a vertex -/

/-- **The two disk bounds of a vertex with `1/2 ≤ Re s ≤ 4`, `|Im s| ≤ H ≤ J + 8`**, stated for
a term `r` equal to the vertex: `|r| ≤ A − 1/4` and `|s| ≤ A`. -/
theorem vertex_point_bounds (J H d x v r : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] le d (two*x)) (hr : Γ ⊢[PRAAx] le x (num 4*d))
    (hv : Γ ⊢[PRAAx] le v (two*(d*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (e : Γ ⊢[PRAAx] centeredVertex J d H x v ≐ r) :
    Γ ⊢[PRAAx] bounded r (monus (num 4*anchor J) one) (num 4) ⋏
      bounded (qadd (regularizingFactor (anchor J) r) qone) (anchor J) one := by
  have hA := anchor_positive (Γ := Γ) J
  have rad : Γ ⊢[PRAAx] bounded (centeredVertex J d H x v) (monus (num 4*anchor J) one) (num 4) :=
    centered_vertex_quarter_gap_extended J d H x v hd hl hr
      (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm d H)) hv)
      (le_trans hH (by ipra_le!))
  have zr : Γ ⊢[PRAAx] RetainedLocalEvaluatorAgreement.centeredQuery J x d v (d*H) d ≐ r :=
    (query_eq_vertex J d H x v hd).eqTrans e
  have phase := vertex_ordinate_bound d H v hd hv
  have cancel := GaussianDeterminantSignTransport.negative_involution (ordinate v (d*H) d)
    (GaussianRationalHorner.ofGaussian_canonical (ComplexPhase.numerator v (d*H)) d hd)
  have imag : Γ ⊢[PRAAx] bounded (ordinate v (d*H) d) H one :=
    bound_congr cancel (.eqRefl _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded (RawCharacterNamedRationalPower.weightCoordinate x d) (num 4)
      one :=
    bounded_radius_mono _ x d (num 4) one hd (le_refl one)
      (le_congr (Common.mul_one_right x).eqSymm (.eqRefl _) hr) (radius_bounded x d hd)
  have coord : Γ ⊢[PRAAx] bounded (coordinate x d v (d*H) d) (num 4+H) one :=
    bounded_sum_one real imag
  have pole := chart_coordinate (anchor J) x d v (d*H) d r hA zr.eqSymm
  exact .andI (bound_congr e (.eqRefl _) (.eqRefl _) rad)
    (bound_congr pole.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_congr (add_comm H (num 4)) (.eqRefl _) (height_le_anchor J H hH))
        coord))

/-! ### The coordinates of a point of the region -/

section Region

variable (J ρ : PTm n)

/-- **The vertex of a canonical point with `1/2 ≤ Re s ≤ 4`, `|Im s| ≤ J + 8`.** -/
theorem vertex_coordinates (hc : Γ ⊢[PRAAx] canonical ρ)
    (half : Γ ⊢[PRAAx] le (rawDen ρ+two*realNegative ρ) (two*realPositive J ρ))
    (right : Γ ⊢[PRAAx] le (realPositive J ρ) (num 4*rawDen ρ+realNegative ρ))
    (down : Γ ⊢[PRAAx] le (imagNegative ρ) (rawDen ρ*(J+num 8)+imagPositive ρ))
    (up : Γ ⊢[PRAAx] le (imagPositive ρ) (rawDen ρ*(J+num 8)+imagNegative ρ)) :
    Γ ⊢[PRAAx] (centeredVertex J (rawDen ρ) (J+num 8) (rootAbscissa J ρ)
        (rightVertexRow (J+num 8) ρ) ≐ ρ) ⋏
      (le (rawDen ρ) (two*rootAbscissa J ρ) ⋏
      (le (rootAbscissa J ρ) (num 4*rawDen ρ) ⋏
        le (rightVertexRow (J+num 8) ρ) (two*(rawDen ρ*(J+num 8))))) := by
  let D := rawDen ρ
  let P := realPositive J ρ
  let N := realNegative ρ
  have order : Γ ⊢[PRAAx] le N P := by ipra_le! with [half]
  have ex : Γ ⊢[PRAAx] P ≐ N+rootAbscissa J ρ := eq_add_of_le order
  have ey : Γ ⊢[PRAAx] D*(J+num 8)+imagPositive ρ ≐
      imagNegative ρ+rightVertexRow (J+num 8) ρ := eq_add_of_le down
  exact .andI (canonical_vertex J (J+num 8) ρ hc order down)
    (.andI (by ipra_le! with [half, ex]) (.andI (by ipra_le! with [right, ex])
      (by ipra_le! with [up, ey])))

/-- **The three bounds on a canonical point with `1/2 ≤ Re s ≤ 4`, `|Im s| ≤ J + 8`**:
`|ρ| ≤ A − 1/4`, `Re s ≥ 1/2` in the form of `realNumerator`, and `|s| ≤ A`. -/
theorem point_bounds (hc : Γ ⊢[PRAAx] canonical ρ)
    (half : Γ ⊢[PRAAx] le (rawDen ρ+two*realNegative ρ) (two*realPositive J ρ))
    (right : Γ ⊢[PRAAx] le (realPositive J ρ) (num 4*rawDen ρ+realNegative ρ))
    (down : Γ ⊢[PRAAx] le (imagNegative ρ) (rawDen ρ*(J+num 8)+imagPositive ρ))
    (up : Γ ⊢[PRAAx] le (imagPositive ρ) (rawDen ρ*(J+num 8)+imagNegative ρ)) :
    Γ ⊢[PRAAx] bounded ρ (monus (num 4*anchor J) one) (num 4) ⋏
      (le (rawDen ρ) (two*realNumerator (anchor J) ρ) ⋏
        bounded (qadd (regularizingFactor (anchor J) ρ) qone) (anchor J) one) := by
  let D := rawDen ρ
  let N := realNegative ρ
  let P₂ := anchor J*rawDen ρ+(re (rawGaussian ρ)).pos
  have vc := vertex_coordinates J ρ hc half right down up
  have vb := vertex_point_bounds J (J+num 8) (rawDen ρ) (rootAbscissa J ρ)
    (rightVertexRow (J+num 8) ρ) ρ (raw_den_positive ρ) vc.andE₂.andE₁ vc.andE₂.andE₂.andE₁
    vc.andE₂.andE₂.andE₂ (le_refl _) vc.andE₁
  have eP : Γ ⊢[PRAAx] realPositive J ρ ≐ P₂ := add_comm _ _
  have order : Γ ⊢[PRAAx] le N P₂ := by ipra_le! with [half, eP]
  have e₂ : Γ ⊢[PRAAx] P₂ ≐ N+monus P₂ N := eq_add_of_le order
  have hhalf : Γ ⊢[PRAAx] le D (two*monus P₂ N) := by ipra_le! with [half, eP, e₂]
  exact .andI vb.andE₁ (.andI hhalf vb.andE₂)

/-- **The coordinates of a point of the enlarged rectangle right of the lowered cut.** -/
theorem region_coordinates (T S U a G : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (right : Γ ⊢[PRAAx] le (G*realPositive J ρ) (G*(two*rawDen ρ+realNegative ρ)+a*rawDen ρ))
    (up : Γ ⊢[PRAAx] le (G*(S*imagPositive ρ))
      (G*(U*rawDen ρ+S*imagNegative ρ)+S*(a*rawDen ρ)))
    (down : Γ ⊢[PRAAx] le (G*(S*imagNegative ρ))
      (G*(U*rawDen ρ+S*imagPositive ρ)+S*(a*rawDen ρ)))
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*(G*rawDen ρ)+(num 16*T)*(G*realNegative ρ))
      ((num 16*T)*(G*realPositive J ρ+a*rawDen ρ))) :
    Γ ⊢[PRAAx] le (rawDen ρ+two*realNegative ρ) (two*realPositive J ρ) ⋏
      (le (realPositive J ρ) (num 3*rawDen ρ+realNegative ρ) ⋏
      (le (imagNegative ρ) (rawDen ρ*(J+num 8)+imagPositive ρ) ⋏
        le (imagPositive ρ) (rawDen ρ*(J+num 8)+imagNegative ρ))) := by
  let D := rawDen ρ
  let P := realPositive J ρ
  let N := realNegative ρ
  let P' := imagPositive ρ
  let N' := imagNegative ρ
  have h16 : Γ ⊢[PRAAx] le one (num 16*T) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 15)) hT
  have haG' : Γ ⊢[PRAAx] le a G :=
    le_trans (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a h16)) haG
  have hc : Γ ⊢[PRAAx] le one ((num 8*T)*G) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 7)) hT) hG
  have hGS : Γ ⊢[PRAAx] le one (G*S) := Common.one_le_mul _ _ hG hS
  have aD : Γ ⊢[PRAAx] le (((num 16*T)*a)*D) (G*D) := mul_le_mul_right D haG
  have aD' : Γ ⊢[PRAAx] le (a*D) (G*D) := mul_le_mul_right D haG'
  have uD : Γ ⊢[PRAAx] le (G*(U*D)) (G*((S*succ J)*D)) :=
    mul_le_mul_left G (mul_le_mul_right D hU)
  have saD : Γ ⊢[PRAAx] le (S*(a*D)) (S*(G*D)) := mul_le_mul_left S aD'
  have c₁ : Γ ⊢[PRAAx] le (D+two*N) (two*P) :=
    Common.mul_cancel_le hc (le_of_lt (by ipra_le! with [cut, aD] :
      Γ ⊢[PRAAx] lt (((num 8*T)*G)*(D+two*N)) (((num 8*T)*G)*(two*P))))
  have c₂ : Γ ⊢[PRAAx] le P (num 3*D+N) :=
    Common.mul_cancel_le hG (by ipra_le! with [right, aD'])
  have c₃ : Γ ⊢[PRAAx] le N' (D*(J+num 8)+P') :=
    Common.mul_cancel_le hGS (by ipra_le! with [down, uD, saD])
  have c₄ : Γ ⊢[PRAAx] le P' (D*(J+num 8)+N') :=
    Common.mul_cancel_le hGS (by ipra_le! with [up, uD, saD])
  exact .andI c₁ (.andI c₂ (.andI c₃ c₄))

/-- **The three bounds on a canonical point of the enlarged rectangle right of the lowered cut.** -/
theorem enlarged_point_bounds (T S U a G : PTm n) (hc : Γ ⊢[PRAAx] canonical ρ)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (right : Γ ⊢[PRAAx] le (G*realPositive J ρ) (G*(two*rawDen ρ+realNegative ρ)+a*rawDen ρ))
    (up : Γ ⊢[PRAAx] le (G*(S*imagPositive ρ))
      (G*(U*rawDen ρ+S*imagNegative ρ)+S*(a*rawDen ρ)))
    (down : Γ ⊢[PRAAx] le (G*(S*imagNegative ρ))
      (G*(U*rawDen ρ+S*imagPositive ρ)+S*(a*rawDen ρ)))
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*(G*rawDen ρ)+(num 16*T)*(G*realNegative ρ))
      ((num 16*T)*(G*realPositive J ρ+a*rawDen ρ))) :
    Γ ⊢[PRAAx] bounded ρ (monus (num 4*anchor J) one) (num 4) ⋏
      (le (rawDen ρ) (two*realNumerator (anchor J) ρ) ⋏
        bounded (qadd (regularizingFactor (anchor J) ρ) qone) (anchor J) one) := by
  have rc := region_coordinates J ρ T S U a G hG hT hS hU haG right up down cut
  exact point_bounds J ρ hc rc.andE₁
    (le_trans rc.andE₂.andE₁ (by ipra_le!)) rc.andE₂.andE₂.andE₁ rc.andE₂.andE₂.andE₂

end Region

#print axioms canonical_vertex
#print axioms vertex_point_bounds
#print axioms vertex_coordinates
#print axioms point_bounds
#print axioms region_coordinates
#print axioms enlarged_point_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsRegion
