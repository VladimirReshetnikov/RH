import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsRegion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentVertex

/-!
# A grid vertex with a signed ordinate: readback, distance, position

`centeredVertex J S 0 i j` is the chart point `(i/S − anchor J) + (j/S)·√−1` and
`VerticalSegmentVertex.mirrorVertex J S i j` is `(i/S − anchor J) − (j/S)·√−1`. A point selected by
floors from a canonical point of either half plane must be ONE term; it is

    `signedVertex J S i p b = (i/S − anchor J) + ((p − b)/S)·√−1`,

with the integer ordinate `p − b` given by a pair of natural numbers (`signedNumerator J S i p b` is
its Gaussian numerator over `S`).

## Results (arbitrary terms, arbitrary context)

* `signed_vertex_canonical`, `signed_vertex_represents`;
* `signed_upper`: if `b ≐ 0`, then `signedVertex J S i p b ≐ centeredVertex J S 0 i p`;
* `signed_lower`: if `p ≐ 0`, then `signedVertex J S i p b ≐ mirrorVertex J S i b`;
* `signed_raw_distance`: the signed vertex represents the point with zero error even for a
  noncanonical input code;
* `canonical_signed`: a canonical `ρ` with `Re s ≥ 0` (`realNegative ρ ≤ realPositive J ρ`) IS
  `signedVertex J (rawDen ρ) (rootAbscissa J ρ) (imagPositive ρ) (imagNegative ρ)`
  (`HighStageRootsRegion.canonical_vertex` without the shift of the ordinate by a height `H`);
* `signed_distance`: for two signed vertices with denominators `D`, `S`, abscissas `x`, `a` and
  ordinates `p − b`, `p′ − b′`: if

      `S·x ≤ D·a ≤ S·x + D`                       (`0 ≤ a/S − x/D ≤ 1/S`),
      `|S·(p − b) − D·(p′ − b′)| ≤ D`             (`|(p − b)/D − (p′ − b′)/S| ≤ 1/S`; two cleared
                                                   inequalities between natural numbers),

  then the distance of the two points is at most `2/S` (the sharp bound is `√2/S`);
* `signed_position_of_difference`, `signed_position`: if `1/2 ≤ a/S ≤ 4` and `|p − b| ≤ (J+12)·S`, then
  `|signedVertex J S a p b| ≤ (40·anchor J − 19)/40`, the position that
  `FloorFromMarginCaps.wide_caps` asks for. (Cleared, with `R = 40·anchor J − 19`:
  `R²S² − 1600·((S·anchor J − a)² + (p − b)²)` is a sum of products of slacks; the height enters
  through `1600·(J+12)² ≤ R`.)

Not proved here: nothing about a table. The hypotheses displayed are all there is.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverVertex

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale normSq normSq_eval normSq_code eval_re_code eval_im_code)
open GaussianRationalHorner (canonical canonical_pair canonical_unique represents represents_congr
  represents_rescale scalar_congr)
open GaussianRationalL1 (rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded bounded_of_cleared bounded_difference_iff)
open GaussianRootAlgebra (equal_of_values equal_symm equal_refl re_sub im_sub re_scale im_scale)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_at_least_1024)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open VerticalSegmentVertex (mirrorVertex mirrorNumerator mirror_vertex_canonical
  mirror_vertex_represents vertical_vertex_canonical index_le_anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The vertex -/

/-- The numerator `(i − S·anchor J) + (p − b)·√−1`. -/
def signedNumerator (J S i p b : PTm n) : PTm n := code ⟨i, S*anchor J⟩ ⟨p, b⟩

/-- **The vertex with a signed ordinate**: the chart point `(i/S − anchor J) + ((p − b)/S)·√−1`. -/
def signedVertex (J S i p b : PTm n) : PTm n :=
  pairT (normalize (⟨i, S*anchor J⟩ : ZT n) S) (normalize (⟨p, b⟩ : ZT n) S)

ipra_subst signedVertex [RationalIntegerNormalization.subst_normalize, ZT.subst,
  QuarticTaylorCoefficientProgram.subst_anchor]

theorem signed_vertex_canonical (J S i p b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (signedVertex J S i p b) :=
  canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)

theorem signed_vertex_represents (J S i p b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (signedVertex J S i p b) (signedNumerator J S i p b) S := by
  refine .andI
    (scalar_congr (fst_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
    (scalar_congr (snd_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
  · apply ZT.derive; rw [signedNumerator, eval_re_code]
  · apply ZT.derive; rw [signedNumerator, eval_im_code]

/-- **Above the axis the signed vertex is the centred vertex.** -/
theorem signed_upper (J S i p b : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hb : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] signedVertex J S i p b ≐ centeredVertex J S zero i p :=
  canonical_unique _ _ _ _ (signed_vertex_canonical J S i p b hS) (vertical_vertex_canonical J S i p hS) hS
    (represents_congr (.eqRefl _) (by
      apply equal_of_values
      · simp only [signedNumerator, vertexNumerator, eval_re_code]
      · simp only [signedNumerator, vertexNumerator, eval_im_code]
        simp only [ZT.toZ]; linear_combination (norm := ipra_close) -natEq hb) (.eqRefl _)
      (signed_vertex_represents J S i p b hS))
    (centered_vertex_represents J S zero i p hS)

/-- **Below the axis the signed vertex is the mirror vertex.** -/
theorem signed_lower (J S i p b : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hp : Γ ⊢[PRAAx] p ≐ zero) :
    Γ ⊢[PRAAx] signedVertex J S i p b ≐ mirrorVertex J S i b :=
  canonical_unique _ _ _ _ (signed_vertex_canonical J S i p b hS) (mirror_vertex_canonical J S i b hS) hS
    (represents_congr (.eqRefl _) (by
      apply equal_of_values
      · simp only [signedNumerator, mirrorNumerator, eval_re_code]
      · simp only [signedNumerator, mirrorNumerator, eval_im_code]
        simp only [ZT.toZ]; linear_combination (norm := ipra_close) natEq hp) (.eqRefl _)
      (signed_vertex_represents J S i p b hS))
    (mirror_vertex_represents J S i b hS)

/-! ### The readback of a canonical point -/

private theorem raw_at_signed_numerator (J r : PTm n)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r)) :
    Γ ⊢[PRAAx] represents r
      (signedNumerator J (rawDen r) (rootAbscissa J r) (imagPositive r) (imagNegative r)) (rawDen r) :=
  represents_congr (.eqRefl _) (equal_symm (by
      apply equal_of_values
      · rw [signedNumerator, eval_re_code]; simp only [ZT.toZ]
        have ex := natEq (eq_add_of_le order)
        change Groth.ι (Q.mk Γ (realPositive J r)) =
          Groth.ι (Q.mk Γ (realNegative r+rootAbscissa J r)) at ex
        simp only [realPositive,realNegative,Q.mk_add,Q.mk_mul,map_add,map_mul] at ex
        ipra_simps; linear_combination -ex
      · dsimp only [imagPositive, imagNegative]; rw [signedNumerator, eval_im_code]))
      (.eqRefl _) (raw_represents r)

/-- The signed vertex with the raw coordinates has distance zero from
the original point, even if its code is not in canonical form. -/
theorem signed_raw_distance (J r : PTm n)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r)) :
    Γ ⊢[PRAAx] distanceBounded
      (signedVertex J (rawDen r) (rootAbscissa J r) (imagPositive r) (imagNegative r)) r zero one := by
  have hd := raw_den_positive (Γ := Γ) r
  refine (bounded_difference_iff _ _ _ _ _ zero one hd (le_refl one)
    (signed_vertex_represents _ _ _ _ _ hd) (raw_at_signed_numerator J r order)).iffMpr ?_
  ipra_le 0 using
    simp only [normSq_eval, re_sub, im_sub]
    ring

/-- **A canonical point with `Re s ≥ 0` is the signed vertex of its own denominator and
coordinates.** -/
theorem canonical_signed (J r : PTm n) (hc : Γ ⊢[PRAAx] canonical r)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r)) :
    Γ ⊢[PRAAx] signedVertex J (rawDen r) (rootAbscissa J r) (imagPositive r) (imagNegative r) ≐
      r := by
  have hd := raw_den_positive (Γ := Γ) r
  exact canonical_unique _ r
    (signedNumerator J (rawDen r) (rootAbscissa J r) (imagPositive r) (imagNegative r)) (rawDen r)
    (signed_vertex_canonical J (rawDen r) (rootAbscissa J r) (imagPositive r) (imagNegative r) hd) hc hd
    (signed_vertex_represents J (rawDen r) (rootAbscissa J r) (imagPositive r) (imagNegative r) hd)
    (raw_at_signed_numerator J r order)

/-! ### The distance of two signed vertices -/

/-- The value of the squared norm of the difference of the two numerators over the common
denominator `D·S`. -/
theorem difference_norm (J D S x p b a p' b' : PTm n) :
    𝔞 (normSq (GaussianRootAlgebra.sub (scale S (signedNumerator J D x p b))
        (scale D (signedNumerator J S a p' b')))) =
      (𝔞 S*𝔞 x-𝔞 D*𝔞 a)^2+(𝔞 S*(𝔞 p-𝔞 b)-𝔞 D*(𝔞 p'-𝔞 b'))^2 := by
  simp only [normSq_eval, re_sub, im_sub, re_scale, im_scale, signedNumerator, eval_re_code,
    eval_im_code]
  simp only [ZT.toZ]; ipra_simps; ring

/-- **Two signed vertices whose coordinates differ by at most `1/S` are within `2/S`.** -/
theorem signed_distance (J D S x p b a p' b' : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (re₁ : Γ ⊢[PRAAx] le (S*x) (D*a)) (re₂ : Γ ⊢[PRAAx] le (D*a) (S*x+D))
    (im₁ : Γ ⊢[PRAAx] le (S*p+D*b') (D*p'+S*b+D))
    (im₂ : Γ ⊢[PRAAx] le (D*p'+S*b) (S*p+D*b'+D)) :
    Γ ⊢[PRAAx] distanceBounded (signedVertex J D x p b) (signedVertex J S a p' b') two S := by
  refine (bounded_difference_iff _ _ _ _ (D*S) two S (Common.one_le_mul _ _ hD hS) hS
    (represents_rescale _ _ _ S (signed_vertex_represents J D x p b hD))
    (represents_congr (.eqRefl _) (equal_refl _) (mul_comm S D)
      (represents_rescale _ _ _ D (signed_vertex_represents J S a p' b' hS)))).iffMpr ?_
  ipra_le 𝔞 S*𝔞 S*(sl re₂*(𝔞 D+sl re₁)+sl im₁*sl im₂)+2*𝔞 D*𝔞 D*𝔞 S*𝔞 S using
    (rw [difference_norm]; ring)

/-! ### The position -/

/-- The value of the squared norm of the numerator. -/
theorem signed_norm (J S a p b : PTm n) :
    𝔞 (normSq (signedNumerator J S a p b)) = (𝔞 a-𝔞 S*𝔞 (anchor J))^2+(𝔞 p-𝔞 b)^2 := by
  rw [signedNumerator, normSq_code]; simp only [ZT.toZ]; ipra_simps

/-- **The position of a signed vertex with `1/2 ≤ a/S ≤ 4` and ordinate at most `J + 12` in
modulus**: `|c| ≤ (40·anchor J − 19)/40`. -/
theorem signed_position_of_difference (J S a p b : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*a)) (hr : Γ ⊢[PRAAx] le a (num 4*S))
    (hp : Γ ⊢[PRAAx] le p ((J+num 12)*S+b)) (hb : Γ ⊢[PRAAx] le b ((J+num 12)*S+p)) :
    Γ ⊢[PRAAx] bounded (signedVertex J S a p b) (monus (num 40*anchor J) (num 39)+num 20)
      (num 40) := by
  refine bounded_of_cleared _ _ _ _ _ hS (by ipra_pos) (signed_vertex_represents J S a p b hS) ?_
  have hA : Γ ⊢[PRAAx] le a (S*anchor J) := index_le_anchor J S a hr
  have h39 : Γ ⊢[PRAAx] le (num 39) (num 40*anchor J) := by
    ipra_le 40 * sl (anchor_at_least_1024 (Γ := Γ) J) + 40921
  have hJ2 := Common.mul_le_mul (le_add_left (Γ := Γ) (num 12) J) (le_add_left (Γ := Γ) (num 12) J)
  have eMo : 𝔞 (monus (num 40*anchor J) (num 39)) = 40*𝔞 (anchor J)-39 := by
    linear_combination (norm := ipra_close) -natEq (eq_add_of_le h39)
  ipra_le 𝔞 S*𝔞 S*(39359*((𝔞 J+12)*(𝔞 J+12))+sl hJ2+125)+40*𝔞 S*sl hA+
      20*sl half*((𝔞 (monus (num 40*anchor J) (num 39))+20)*𝔞 S+40*sl hA)+
      1600*sl hp*sl hb using
    (rw [signed_norm, eMo, natEq (QuarticTaylorBudgets.anchor_eq_square (Γ := Γ) J)]; ipra_simps; ring)

/-- The coordinatewise height bounds suffice without comparing the two signs. -/
theorem signed_position (J S a p b : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*a)) (hr : Γ ⊢[PRAAx] le a (num 4*S))
    (hp : Γ ⊢[PRAAx] le p ((J+num 12)*S)) (hb : Γ ⊢[PRAAx] le b ((J+num 12)*S)) :
    Γ ⊢[PRAAx] bounded (signedVertex J S a p b) (monus (num 40*anchor J) (num 39)+num 20)
      (num 40) :=
  signed_position_of_difference J S a p b hS half hr
    (le_trans hp (le_add_right _ _)) (le_trans hb (le_add_right _ _))

#print axioms signed_raw_distance
#print axioms signed_position_of_difference
#print axioms signed_upper
#print axioms signed_lower
#print axioms canonical_signed
#print axioms signed_distance
#print axioms signed_position

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverVertex
