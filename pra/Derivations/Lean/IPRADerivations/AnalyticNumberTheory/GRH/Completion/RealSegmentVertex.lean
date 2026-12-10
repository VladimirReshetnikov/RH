import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacters
import IPRADerivations.Core.CongruenceTactic

/-!
# Real vertices of the chart: position, step, and the radii of the caps

`centeredVertex J S 0 i 0` is the chart point `i/S − anchor J` of the real point `i/S`
(`QuadraticRightBoxGrid.centeredVertex`: the chart of level `J` is the translation by
`anchor J`). For `1/2 ≤ i/S ≤ 4` its absolute value is `anchor J − i/S ≤ anchor J − 1/2`. The
existing bounds (`PrincipalTaylorActiveRadius.centered_vertex_three_eighths_gap`) give
`anchor J − 3/8` for vertices of any height, which is exactly the inner radius
`innerNumerator J/8` of the principal table and leaves no room for a cap on a disk about the
point. Proved here:

* `real_vertex_bound`: `|centeredVertex J S 0 i 0| ≤ (8·anchor J − 4)/8` for `S ≤ 2i`, `i ≤ 4S`;
* `real_vertex_canonical`: the vertex is canonical;
* `real_step`: `centeredVertex J S 0 (i+1) 0 − 1/S ≐ centeredVertex J S 0 i 0`;
* `fit_nonprincipal`, `fit_principal`: the two radius inequalities of
  `MarginFamilyCharacters.character_caps` for `Dc = 8`, `Rn = 16·(8·anchor J − 4)` (over `128`) and
  `Rp = 8·anchor J − 4` (over `8`):
  `Rn·8 + 128 ≤ innerNumerator J·8` (`innerNumerator J = 128·anchor J − 2`) and
  `Rp·8 + 8 ≤ innerNumerator J·8` (`innerNumerator J = 8·anchor J − 3`; this one is an equality);
* `real_caps`: hence all `count q + 1` scheduled tables are capped by `charCap q J` on the disk of
  radius `1/8` about every canonical point `x` with `|x| ≤ (8·anchor J − 4)/8`;
* `real_anchor`: such a point has `|x| ≤ anchor J`.

The statement in the module doc of `MarginFamilyCharacters` (`Dc = 2` for `|x| ≤ anchor J − 1`)
does not apply to the real segment below `1`: there `|x| = anchor J − Re s > anchor J − 1`. The
radius of the caps on the segment `1/2 ≤ Re s < 1` is `1/8`.

Not proved here: nothing about points off the real axis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentVertex

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (subst_centeredVertex)
open ComplexLogarithmRemainder (normSq normSq_code eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents)
open GaussianRationalHorner (canonical canonical_pair canonical_unique represents_congr)
open GaussianRationalMetric (bounded bounded_of_cleared qsub qsub_canonical qsub_represents)
open GaussianRootAlgebra (equal_of_values re_sub im_sub)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_at_least_1024 anchor_positive)
open RationalNormalForm (normalize_well_formed)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open FarRightSums (ordinals)
open MarginFamilyCap (capBlocks)
open MarginFamilyCharacters (charTableF charData charCap character_caps)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

theorem vertex_congr {J J' S S' H H' i i' j j' : PTm n} (hJ : Γ ⊢[PRAAx] J ≐ J')
    (hS : Γ ⊢[PRAAx] S ≐ S') (hH : Γ ⊢[PRAAx] H ≐ H') (hi : Γ ⊢[PRAAx] i ≐ i')
    (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] centeredVertex J S H i j ≐ centeredVertex J' S' H' i' j' := by
  ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hJ, hS, hH, hi, hj] using [subst_centeredVertex]

theorem real_vertex_canonical (J S i : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (centeredVertex J S zero i zero) :=
  canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)

/-- **A real vertex with real part in `[1/2, 4]`**: `|i/S − anchor J| ≤ anchor J − 1/2`. -/
theorem real_vertex_bound (J S i : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S zero i zero) (monus (num 8*anchor J) (num 4))
      (num 8) := by
  have hA : Γ ⊢[PRAAx] le i (S*anchor J) :=
    le_trans hr (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left S
      (by have := anchor_at_least_1024 (Γ := Γ) J; ipra_le!)))
  have hG : Γ ⊢[PRAAx] le (num 4) (num 8*anchor J) := by
    have := anchor_positive (Γ := Γ) J; ipra_le!
  have ex := natEq (eq_add_of_le hA)
  have hX : Γ ⊢[PRAAx] le (num 8*monus (S*anchor J) i) (monus (num 8*anchor J) (num 4)*S) := by
    ipra_le 4*sl hl with 8*ex - 𝔞 S*natEq (eq_add_of_le hG)
  have eNorm : Γ ⊢[PRAAx] normSq (vertexNumerator J S zero i zero) ≐
      monus (S*anchor J) i*monus (S*anchor J) i := by
    apply deriveNat; simp only [vertexNumerator, normSq_code, ZT.toZ]; ipra_simps; rw [ex]; ring
  exact bounded_of_cleared _ _ _ _ _ hS (by ipra_pos) (centered_vertex_represents J S zero i zero hS)
    (by ipra_le sl (Common.mul_le_mul hX hX) with -64 * natEq eNorm)

/-- **The real step**: `centeredVertex J S 0 (i+1) 0 − 1/S ≐ centeredVertex J S 0 i 0`. -/
theorem real_step (J S i : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qsub (centeredVertex J S zero (succ i) zero) (radiusPoint one S) ≐
      centeredVertex J S zero i zero :=
  canonical_unique _ _ _ _ (qsub_canonical _ _) (real_vertex_canonical J S i hS) hS
    (represents_congr (.eqRefl _) (equal_of_values
      (by rw [re_sub]; simp only [vertexNumerator, radiusNumerator, eval_re_code]; simp only [ZT.toZ, ZT.ofNat]; try ipra_simps; ring)
      (by rw [im_sub]; simp only [vertexNumerator, radiusNumerator, eval_im_code]; simp only [ZT.toZ, ZT.ofNat]; try ipra_simps; ring))
      (.eqRefl _) (qsub_represents _ _ _ _ S hS
        (centered_vertex_represents J S zero (succ i) zero hS) (radius_represents one S hS)))
    (centered_vertex_represents J S zero i zero hS)

/-! ### The radii of the caps -/

theorem four_le_anchor (J : PTm n) : Γ ⊢[PRAAx] le (num 4) (num 8*anchor J) := by
  have := anchor_positive (Γ := Γ) J; ipra_le!

/-- `Rn·8 + 128 ≤ innerNumerator J·8` for `Rn = 16·(8·anchor J − 4)`. -/
theorem fit_nonprincipal (J : PTm n) :
    Γ ⊢[PRAAx] le (num 16*monus (num 8*anchor J) (num 4)*num 8+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator J*num 8) := by
  have p7 : Γ ⊢[PRAAx] pw two (num 7) ≐ num 128 := pw_numeral 2 7
  have e7 := natEq p7
  have h2 : Γ ⊢[PRAAx] le two (pw two (num 7)*anchor J) := by
    ipra_le 128 * sl (anchor_positive (Γ := Γ) J) + 126 with 𝔞 (anchor J) * e7
  unfold RetainedTaylorDegreeBudget.innerNumerator RetainedTaylorDegreeBudget.blockSize
  ipra_le 368 with 8 * 𝔞 (anchor J) * e7 + 128 * natEq (eq_add_of_le (four_le_anchor (Γ := Γ) J)) -
    8 * natEq (eq_add_of_le h2)

/-- `Rp·8 + 8 ≤ innerNumerator J·8` for `Rp = 8·anchor J − 4`. -/
theorem fit_principal (J : PTm n) :
    Γ ⊢[PRAAx] le (monus (num 8*anchor J) (num 4)*num 8+num 8)
      (PrincipalRightUniformDerivative.innerNumerator J*num 8) := by
  unfold PrincipalRightUniformDerivative.innerNumerator
  ipra_le 0 with 8 * natEq (eq_add_of_le (four_le_anchor (Γ := Γ) J)) -
    8 * natEq (eq_add_of_le (PrincipalTaylorActiveRadius.three_le_eight_anchor (Γ := Γ) J))

/-- A point with `|x| ≤ (8·anchor J − 4)/8` has `|x| ≤ anchor J`. -/
theorem real_anchor (J x : PTm n)
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 8*anchor J) (num 4)) (num 8)) :
    Γ ⊢[PRAAx] bounded x (anchor J) one :=
  bounded_radius_mono x _ (num 8) (anchor J) one (by ipra_pos) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _) (Common.monus_le_self _ _)) hx

/-- The same point in the format of the inner disk of the nonprincipal tables. -/
theorem real_inner (J x : PTm n)
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 8*anchor J) (num 4)) (num 8)) :
    Γ ⊢[PRAAx] bounded x (num 16*monus (num 8*anchor J) (num 4)) (num 128) :=
  bounded_radius_mono x _ (num 8) _ (num 128) (by ipra_pos) (by ipra_pos) (by ipra_le!) hx

/-- **The caps of the tables of all characters on the disk of radius `1/8` about a point of the
real segment.** -/
theorem real_caps (q J k kp x : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 8*anchor J) (num 4)) (num 8)) :
    Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one (num 8) (charCap q J) :=
  character_caps q J k kp x (num 16*monus (num 8*anchor J) (num 4))
    (monus (num 8*anchor J) (num 4)) (num 8) hq (by ipra_pos) (real_inner J x hx)
    (fit_nonprincipal J) hx (fit_principal J)

#print axioms real_vertex_bound
#print axioms real_step
#print axioms fit_nonprincipal
#print axioms fit_principal
#print axioms real_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentVertex
