import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentVertex

/-!
# Vertices above and below a point of the real segment: step, position, room

`centeredVertex J S 0 i j` is the chart point `(i/S − anchor J) + (j/S)·√−1` of the point
`i/S + (j/S)·√−1` (`QuadraticRightBoxGrid.centeredVertex`; the chart of level `J` is the
translation by `anchor J`). Its mirror image `(i/S − anchor J) − (j/S)·√−1` is not a
`centeredVertex` with `H = 0`; it is defined here as `mirrorVertex J S i j`.

## The room (the geometric fact)

`character_margin_floor` takes the position of a mesh point in the principal inner disk as
`|c| ≤ Rp/8` with a NATURAL number `Rp` of eighths, and the radius inequality
`Rp·Dc + 8 ≤ (8·anchor J − 3)·Dc`. For every `Dc ≥ 8` this is `Rp ≤ 8·anchor J − 4` (for
`Dc < 8` it is stronger), so in this format the admissible position is `|c| ≤ anchor J − 1/2`
whatever the radius denominator `Dc` is: a larger `Dc` gives nothing, and `Dc = 8` with
`Rp = 8·anchor J − 4` (the radius of the real segment, `RealSegmentVertex`) is the largest
admissible principal disk. The nonprincipal inequality `Rn·Dc + 128 ≤ (128·anchor J − 2)·Dc`
is not binding (`Rn ≤ 128·anchor J − 18` at `Dc = 8`); `Rn = 16·Rp` is the same disk in its
format. A cap lemma with a finer denominator for `Rp` (not available in
`MarginFamilyCharacters`, where the denominator `8` is fixed) would allow
`|c| ≤ anchor J − 3/8 − 1/Dc`. For the point `σ + τ·√−1`, `σ = i/S`, `τ = j/S`,

    `|c|² = (anchor J − σ)² + τ² ≤ (anchor J − 1/2)²   ⟺   τ² ≤ (σ − 1/2)·(2·anchor J − σ − 1/2)`.

At `σ = 1/2` this is `τ = 0`: no room above the real axis. With `d = 2i − S` (so
`σ − 1/2 = d/(2S)`) the condition is, exactly,

    `4·j² + d² + 2·d·S ≤ 4·d·S·anchor J`                                   (`room`).

## Results (arbitrary terms, arbitrary context)

* `upStep S`, `downStep S`: the Gaussian rationals `−√−1/S` and `√−1/S`; `up_step_bounded`,
  `down_step_bounded`: `|h| ≤ 1/S`;
* `vertical_vertex_canonical`, `mirror_vertex_canonical`: the vertices are canonical;
* `vertical_step`: `centeredVertex J S 0 i j − upStep S ≐ centeredVertex J S 0 i (j+1)`;
* `mirror_step`: `mirrorVertex J S i j − downStep S ≐ mirrorVertex J S i (j+1)`;
* `mirror_foot`: `mirrorVertex J S i 0 ≐ centeredVertex J S 0 i 0`;
* `cleared_room`: the inequality between the cleared squares from `room`;
* `vertical_vertex_bound`, `mirror_vertex_bound`: under `room` (and `i ≤ 4S`)
  `|vertex| ≤ (8·anchor J − 4)/8`;
* `room_of_gap`: a sufficient condition for `room`: if `σ − 1/2 ≥ 1/m` (`2S ≤ m·d`), `i ≤ 4S`,
  `j ≤ U·S` and `U²·m ≤ 2047·(J+12)²`, then `room` holds. For instance `σ ≥ 1/2 + 1/2047` allows
  the height `U = J + 12`.

Not proved here (explicit hypotheses): `1 ≤ S`, `2i = S + d`, `i ≤ 4S`, and `room` (or the
hypotheses of `room_of_gap`). Nothing is proved for `σ = 1/2`, `τ ≠ 0`: there the statement
`|c| ≤ (8·anchor J − 4)/8` is false.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentVertex

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code normSq normSq_code eval_re_code eval_im_code)
open GaussianRationalHorner (ofGaussian ofGaussian_represents canonical canonical_pair
  canonical_unique represents represents_congr scalar_congr)
open GaussianRationalMetric (bounded bounded_of_cleared qsub qsub_canonical qsub_represents)
open GaussianRootAlgebra (equal_of_values re_sub im_sub)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_at_least_1024)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open RealSegmentVertex (four_le_anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The two vertical steps -/

/-- The numerator `−√−1`. -/
def upNumerator : PTm n := code (ZT.ofNat zero) ⟨zero, one⟩

/-- **The step up**: the Gaussian rational `−√−1/S`, so that `c − upStep S = c + √−1/S`. -/
def upStep (S : PTm n) : PTm n := ofGaussian upNumerator S

/-- The numerator `√−1`. -/
def downNumerator : PTm n := code (ZT.ofNat zero) (ZT.ofNat one)

/-- **The step down**: the Gaussian rational `√−1/S`, so that `c − downStep S = c − √−1/S`. -/
def downStep (S : PTm n) : PTm n := ofGaussian downNumerator S

ipra_subst upNumerator [ZT.subst, ZT.ofNat]
ipra_subst upStep
ipra_subst downNumerator
ipra_subst downStep

theorem up_numerator_norm : Γ ⊢[PRAAx] normSq (upNumerator : PTm n) ≐ one := by
  apply deriveNat
  rw [upNumerator, normSq_code]
  simp only [ZT.toZ, ZT.ofNat]
  ipra_simps
  ring

theorem down_numerator_norm : Γ ⊢[PRAAx] normSq (downNumerator : PTm n) ≐ one := by
  apply deriveNat
  rw [downNumerator, normSq_code]
  simp only [ZT.toZ, ZT.ofNat]
  ipra_simps
  ring

theorem up_step_represents (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (upStep S) upNumerator S := ofGaussian_represents _ _ hS

theorem down_step_represents (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (downStep S) downNumerator S := ofGaussian_represents _ _ hS

/-- `|upStep S| ≤ 1/S`. -/
theorem up_step_bounded (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (upStep S) one S := by
  apply bounded_of_cleared _ _ _ _ _ hS hS (up_step_represents S hS)
  exact le_congr ((congrMul (.eqRefl _) up_numerator_norm).eqTrans (by ipra_ring)).eqSymm
    (.eqRefl _) (le_refl _)

/-- `|downStep S| ≤ 1/S`. -/
theorem down_step_bounded (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (downStep S) one S := by
  apply bounded_of_cleared _ _ _ _ _ hS hS (down_step_represents S hS)
  exact le_congr ((congrMul (.eqRefl _) down_numerator_norm).eqTrans (by ipra_ring)).eqSymm
    (.eqRefl _) (le_refl _)

/-! ### The vertices above the real axis -/

theorem vertical_vertex_canonical (J S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (centeredVertex J S zero i j) :=
  canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)

/-- **The step up**: `centeredVertex J S 0 i j − (−√−1/S) ≐ centeredVertex J S 0 i (j+1)`. -/
theorem vertical_step (J S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qsub (centeredVertex J S zero i j) (upStep S) ≐
      centeredVertex J S zero i (succ j) := by
  have rep := qsub_represents _ _ _ _ S hS
    (centered_vertex_represents J S zero i j hS) (up_step_represents S hS)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (vertexNumerator J S zero i j) upNumerator)
      (vertexNumerator J S zero i (succ j)) := by
    apply equal_of_values
    · rw [re_sub]
      simp only [vertexNumerator, upNumerator, eval_re_code]
      simp only [ZT.toZ, ZT.ofNat]
      try ipra_simps
      ring
    · rw [im_sub]
      simp only [vertexNumerator, upNumerator, eval_im_code]
      simp only [ZT.toZ]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qsub_canonical _ _) (vertical_vertex_canonical J S i (succ j) hS)
    hS (represents_congr (.eqRefl _) e (.eqRefl _) rep)
    (centered_vertex_represents J S zero i (succ j) hS)

/-! ### The vertices below the real axis -/

/-- The numerator `(i − S·anchor J) − j·√−1`. -/
def mirrorNumerator (J S i j : PTm n) : PTm n := code ⟨i, S*anchor J⟩ ⟨zero, j⟩

/-- **The mirror vertex**: the chart point `(i/S − anchor J) − (j/S)·√−1`. -/
def mirrorVertex (J S i j : PTm n) : PTm n :=
  pairT (normalize (⟨i, S*anchor J⟩ : ZT n) S) (normalize (⟨zero, j⟩ : ZT n) S)

ipra_subst mirrorVertex [RationalIntegerNormalization.subst_normalize, ZT.subst,
  QuarticTaylorCoefficientProgram.subst_anchor]

theorem mirror_vertex_canonical (J S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (mirrorVertex J S i j) :=
  canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)

theorem mirror_vertex_represents (J S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (mirrorVertex J S i j) (mirrorNumerator J S i j) S := by
  refine .andI
    (scalar_congr (fst_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
    (scalar_congr (snd_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
  · apply ZT.derive
    rw [mirrorNumerator, eval_re_code]
  · apply ZT.derive
    rw [mirrorNumerator, eval_im_code]

/-- **The step down**: `mirrorVertex J S i j − √−1/S ≐ mirrorVertex J S i (j+1)`. -/
theorem mirror_step (J S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qsub (mirrorVertex J S i j) (downStep S) ≐ mirrorVertex J S i (succ j) := by
  have rep := qsub_represents _ _ _ _ S hS
    (mirror_vertex_represents J S i j hS) (down_step_represents S hS)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (mirrorNumerator J S i j) downNumerator)
      (mirrorNumerator J S i (succ j)) := by
    apply equal_of_values
    · rw [re_sub]
      simp only [mirrorNumerator, downNumerator, eval_re_code]
      simp only [ZT.toZ, ZT.ofNat]
      try ipra_simps
      ring
    · rw [im_sub]
      simp only [mirrorNumerator, downNumerator, eval_im_code]
      simp only [ZT.toZ, ZT.ofNat]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qsub_canonical _ _) (mirror_vertex_canonical J S i (succ j) hS)
    hS (represents_congr (.eqRefl _) e (.eqRefl _) rep)
    (mirror_vertex_represents J S i (succ j) hS)

/-- **The foot of the mirror mesh is the real vertex.** -/
theorem mirror_foot (J S i : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] mirrorVertex J S i zero ≐ centeredVertex J S zero i zero := by
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (mirrorNumerator J S i zero)
      (vertexNumerator J S zero i zero) := by
    apply equal_of_values
    · simp only [mirrorNumerator, vertexNumerator, eval_re_code]
    · simp only [mirrorNumerator, vertexNumerator, eval_im_code]
      simp only [ZT.toZ]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ _ (mirror_vertex_canonical J S i zero hS)
    (vertical_vertex_canonical J S i zero hS) hS
    (represents_congr (.eqRefl _) e (.eqRefl _) (mirror_vertex_represents J S i zero hS))
    (centered_vertex_represents J S zero i zero hS)

/-! ### The position -/

/-- **The cleared form of the position bound.** With `X = S·anchor J − i`, `d = 2i − S` and a
squared numerator `N = X² + j²`: `room` gives `64·N ≤ (8·anchor J − 4)²·S²`. -/
theorem cleared_room (J S i j d N : PTm n)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (room : Γ ⊢[PRAAx] le (num 4*(j*j)+d*d+two*(d*S)) (num 4*(d*(S*anchor J))))
    (eN : Γ ⊢[PRAAx] N ≐ monus (S*anchor J) i*monus (S*anchor J) i+j*j) :
    Γ ⊢[PRAAx] le ((num 8*num 8)*N)
      ((monus (num 8*anchor J) (num 4)*monus (num 8*anchor J) (num 4))*(S*S)) := by
  have hq : Γ ⊢[PRAAx] le (num 8) (anchor J) :=
    le_trans (le_of_eq_add (d := num 1016) (by ipra_ring)) (anchor_at_least_1024 J)
  have hA : Γ ⊢[PRAAx] le i (S*anchor J) :=
    le_trans hr (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left S
      (le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) hq)))
  have ex := natEq (eq_add_of_le hA)
  have eg := natEq (eq_add_of_le (four_le_anchor (Γ := Γ) J))
  have ed' := natEq ed
  have hX : Γ ⊢[PRAAx] num 8*monus (S*anchor J) i+num 4*d ≐
      monus (num 8*anchor J) (num 4)*S := by
    apply deriveNat
    ipra_simps
    linear_combination -8*ex + 𝔞 S*eg - 4*ed'
  have eX := natEq hX
  have eN' := natEq eN
  ipra_le 16 * sl room with -64 * eN' +
    (4*𝔞 d - 𝔞 (monus (num 8*anchor J) (num 4))*𝔞 S - 8*𝔞 (monus (S*anchor J) i)) * eX -
    8*𝔞 d*𝔞 S*eg

theorem vertical_numerator_norm (J S i j : PTm n) (hA : Γ ⊢[PRAAx] le i (S*anchor J)) :
    Γ ⊢[PRAAx] normSq (vertexNumerator J S zero i j) ≐
      monus (S*anchor J) i*monus (S*anchor J) i+j*j := by
  have ex := natEq (eq_add_of_le hA)
  apply deriveNat
  ipra_simps
  simp only [vertexNumerator, normSq_code]
  simp only [ZT.toZ]
  ipra_simps
  rw [ex]
  ring

theorem mirror_numerator_norm (J S i j : PTm n) (hA : Γ ⊢[PRAAx] le i (S*anchor J)) :
    Γ ⊢[PRAAx] normSq (mirrorNumerator J S i j) ≐
      monus (S*anchor J) i*monus (S*anchor J) i+j*j := by
  have ex := natEq (eq_add_of_le hA)
  apply deriveNat
  ipra_simps
  simp only [mirrorNumerator, normSq_code]
  simp only [ZT.toZ]
  ipra_simps
  rw [ex]
  ring

theorem index_le_anchor (J S i : PTm n) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    Γ ⊢[PRAAx] le i (S*anchor J) :=
  le_trans hr (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left S
    (le_trans (le_of_eq_add (d := num 1020) (by ipra_ring)) (anchor_at_least_1024 J))))

/-- **A vertex above the real axis**: under `room`, `|c| ≤ (8·anchor J − 4)/8`. -/
theorem vertical_vertex_bound (J S i j d : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (room : Γ ⊢[PRAAx] le (num 4*(j*j)+d*d+two*(d*S)) (num 4*(d*(S*anchor J)))) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S zero i j) (monus (num 8*anchor J) (num 4))
      (num 8) :=
  bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 7))
    (centered_vertex_represents J S zero i j hS)
    (cleared_room J S i j d _ ed hr room
      (vertical_numerator_norm J S i j (index_le_anchor J S i hr)))

/-- **A vertex below the real axis**: under `room`, `|c| ≤ (8·anchor J − 4)/8`. -/
theorem mirror_vertex_bound (J S i j d : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (room : Γ ⊢[PRAAx] le (num 4*(j*j)+d*d+two*(d*S)) (num 4*(d*(S*anchor J)))) :
    Γ ⊢[PRAAx] bounded (mirrorVertex J S i j) (monus (num 8*anchor J) (num 4)) (num 8) :=
  bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 7))
    (mirror_vertex_represents J S i j hS)
    (cleared_room J S i j d _ ed hr room
      (mirror_numerator_norm J S i j (index_le_anchor J S i hr)))

/-! ### A sufficient condition for the room -/

/-- **The room from a gap to the critical line.** If `σ − 1/2 ≥ 1/m` (`2S ≤ m·d`), `i ≤ 4S`,
`j ≤ U·S` and `U²·m ≤ 2047·(J+12)²`, then `4·j² + d² + 2·d·S ≤ 4·d·S·anchor J`. -/
theorem room_of_gap (J S i j d m U : PTm n)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (gap : Γ ⊢[PRAAx] le (two*S) (m*d)) (hj : Γ ⊢[PRAAx] le j (U*S))
    (hU : Γ ⊢[PRAAx] le (U*U*m) (num 2047*((J+num 12)*(J+num 12)))) :
    Γ ⊢[PRAAx] le (num 4*(j*j)+d*d+two*(d*S)) (num 4*(d*(S*anchor J))) := by
  have ea : Γ ⊢[PRAAx] anchor J ≐ num 1024*((J+num 12)*(J+num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have ea' := natEq ea
  have ed' := natEq ed
  have hJ : Γ ⊢[PRAAx] le (num 12) (J+num 12) := le_add_left (num 12) J
  have hJ2 := Common.mul_le_mul hJ hJ
  have hj2 := Common.mul_le_mul hj hj
  -- `d ≤ 7·S`
  have hd : Γ ⊢[PRAAx] le d (num 7*S) := by
    ipra_le 2 * sl hr with ed'
  -- `4j² ≤ 4U²S² = 2SU²·2S ≤ 2S·d·U²m ≤ 4094·d·S·(J+12)²`, `d² + 2dS ≤ 9dS ≤ 2·d·S·(J+12)²`
  ipra_le 4 * sl hj2 + 2 * 𝔞 S * 𝔞 U * 𝔞 U * sl gap + 2 * 𝔞 S * 𝔞 d * sl hU + 𝔞 d * sl hd +
      𝔞 d * 𝔞 S * (2 * sl hJ2 + 279) with 4 * 𝔞 d * 𝔞 S * ea'

#print axioms up_step_bounded
#print axioms down_step_bounded
#print axioms vertical_step
#print axioms mirror_step
#print axioms mirror_foot
#print axioms vertical_vertex_bound
#print axioms mirror_vertex_bound
#print axioms room_of_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentVertex
