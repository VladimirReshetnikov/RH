import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentVertex

/-!
# Vertices above and below the real segment in the disk `|c| ≤ anchor J − 7/16`

`VerticalSegmentVertex.vertical_vertex_bound` places the chart point `c` of `σ + τ·√−1`
(`σ = i/S`, `τ = j/S`) in the disk `|c| ≤ anchor J − 1/2`, the largest disk the position format
in whole eighths admits. That needs `τ² ≤ (σ − 1/2)·(2·anchor J − σ − 1/2)` (`room`), which
fails at `σ = 1/2` for every `τ ≠ 0`.

In the fine position format (`FinePositionCaps`) the admissible disk for caps of radius `1/Dc`
is `|c| ≤ anchor J − 3/8 − 1/Dc`. Here `Dc = 16` and the position is stated over `Bp = 16`:

    `|c| ≤ (16·anchor J − 7)/16 = anchor J − 7/16`,       `Rp = 16·anchor J − 7`.

For the point `σ + τ·√−1`,

    `|c|² = (anchor J − σ)² + τ² ≤ (anchor J − 7/16)²  ⟺  τ² ≤ (σ − 7/16)·(2·anchor J − σ − 7/16)`.

With `e = 16·i − 7·S` (`σ − 7/16 = e/(16·S)`) this is, exactly,

    `256·j² + e² + 14·e·S ≤ 32·e·S·anchor J`                                   (`fineRoom`).

For `σ ≥ 1/2` (`2·i = S + d`, so `e = S + 8·d`) and `σ ≤ 4` it holds whenever `τ ≤ U`
(`j ≤ U·S`) with

    `U² ≤ 127·(J+12)²`       (`anchor J = 1024·(J+12)²`; e.g. `U ≤ 11·(J+12)`):

at `σ = 1/2` the exact bound is `τ² ≤ anchor J/8 − 15/256 = 128·(J+12)² − 15/256`.

## Results (arbitrary terms, arbitrary context)

* `fine_cleared_room`: the inequality between the cleared squares from `fineRoom`;
* `fine_vertex_bound_exact`, `fine_mirror_bound_exact`: under `fineRoom` (and `i ≤ 4S`),
  `|vertex| ≤ (16·anchor J − 7)/16`;
* `fine_room_of_half`: `fineRoom` with `e = S + 8·d` from `2·i = S + d`, `i ≤ 4·S`, `j ≤ U·S`,
  `U² ≤ 127·(J+12)²`; `tall_of_eleven`: `U ≤ 11·(J+12)` gives `U² ≤ 127·(J+12)²`;
* `fine_vertex_bound`, `fine_mirror_bound`: hence `|vertex| ≤ (16·anchor J − 7)/16` for EVERY
  real part `1/2 ≤ σ ≤ 4` at heights `τ ≤ U`;
* `fit_fine_principal`: `(Rp·16 + 16)·8 ≤ (8·anchor J − 3)·(16·16)` (an equality:
  `anchor J − 7/16 + 1/16 = anchor J − 3/8`);
* `fit_fine_nonprincipal`: `Rn·16 + 128 ≤ (128·anchor J − 2)·16` for `Rn = 8·(16·anchor J − 7)`
  (not binding: the slack is `736`);
* `fine_inner`: the same disk in the format of the nonprincipal tables;
  `fine_radius_le`: `Rp ≤ 16·anchor J`.

Not proved here (explicit hypotheses): `1 ≤ S`, `2·i = S + d` (the real part is at least `1/2`),
`i ≤ 4·S`, `j ≤ U·S`, `U² ≤ 127·(J+12)²`. Nothing is proved for real parts below `1/2`
(the exact condition `fineRoom` admits `σ > 7/16`; it is not specialised).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionVertex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalMetric (bounded bounded_of_cleared)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RightGridVertexTranslation (centered_vertex_represents)
open VerticalSegmentVertex (mirrorVertex mirror_vertex_represents vertical_numerator_norm
  mirror_numerator_norm index_le_anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

theorem seven_le_anchor (J : PTm n) : Γ ⊢[PRAAx] le (num 7) (num 16*anchor J) := by
  have := anchor_positive (Γ := Γ) J; ipra_le!

/-! ### The position under the exact room -/

/-- **The cleared form of the position bound.** With `X = S·anchor J − i`, `e = 16·i − 7·S` and
a squared numerator `N = X² + j²`: `fineRoom` gives `256·N ≤ (16·anchor J − 7)²·S²`. -/
theorem fine_cleared_room (J S i j e N : PTm n)
    (ee : Γ ⊢[PRAAx] num 16*i ≐ num 7*S+e) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (room : Γ ⊢[PRAAx] le (num 256*(j*j)+e*e+num 14*(e*S)) (num 32*(e*(S*anchor J))))
    (eN : Γ ⊢[PRAAx] N ≐ monus (S*anchor J) i*monus (S*anchor J) i+j*j) :
    Γ ⊢[PRAAx] le ((num 16*num 16)*N)
      ((monus (num 16*anchor J) (num 7)*monus (num 16*anchor J) (num 7))*(S*S)) := by
  have hA := index_le_anchor (Γ := Γ) J S i hr
  have ex := natEq (eq_add_of_le hA)
  have eg := natEq (eq_add_of_le (seven_le_anchor (Γ := Γ) J))
  have ee' := natEq ee
  have hX : Γ ⊢[PRAAx] num 16*monus (S*anchor J) i+e ≐ monus (num 16*anchor J) (num 7)*S := by
    apply deriveNat; ipra_simps; linear_combination -16*ex + 𝔞 S*eg - ee'
  have eX := natEq hX
  have eN' := natEq eN
  ipra_le sl room with -256 * eN' +
    (𝔞 e - 𝔞 (monus (num 16*anchor J) (num 7))*𝔞 S - 16*𝔞 (monus (S*anchor J) i)) * eX -
    2*𝔞 e*𝔞 S*eg

/-- **A vertex above the real axis**: under `fineRoom`, `|c| ≤ (16·anchor J − 7)/16`. -/
theorem fine_vertex_bound_exact (J S i j e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ee : Γ ⊢[PRAAx] num 16*i ≐ num 7*S+e) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (room : Γ ⊢[PRAAx] le (num 256*(j*j)+e*e+num 14*(e*S)) (num 32*(e*(S*anchor J)))) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S zero i j) (monus (num 16*anchor J) (num 7))
      (num 16) :=
  bounded_of_cleared _ _ _ _ _ hS (by ipra_pos)
    (centered_vertex_represents J S zero i j hS)
    (fine_cleared_room J S i j e _ ee hr room
      (vertical_numerator_norm J S i j (index_le_anchor J S i hr)))

/-- **A vertex below the real axis**: under `fineRoom`, `|c| ≤ (16·anchor J − 7)/16`. -/
theorem fine_mirror_bound_exact (J S i j e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ee : Γ ⊢[PRAAx] num 16*i ≐ num 7*S+e) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (room : Γ ⊢[PRAAx] le (num 256*(j*j)+e*e+num 14*(e*S)) (num 32*(e*(S*anchor J)))) :
    Γ ⊢[PRAAx] bounded (mirrorVertex J S i j) (monus (num 16*anchor J) (num 7)) (num 16) :=
  bounded_of_cleared _ _ _ _ _ hS (by ipra_pos)
    (mirror_vertex_represents J S i j hS)
    (fine_cleared_room J S i j e _ ee hr room
      (mirror_numerator_norm J S i j (index_le_anchor J S i hr)))

/-! ### The room for every real part in `[1/2, 4]` -/

/-- `16·i = 7·S + (S + 8·d)` from `2·i = S + d`. -/
theorem fine_offset (S i d : PTm n) (ed : Γ ⊢[PRAAx] two*i ≐ S+d) :
    Γ ⊢[PRAAx] num 16*i ≐ num 7*S+(S+num 8*d) := by
  have ed' := natEq ed
  apply deriveNat; ipra_simps; linear_combination 8*ed'

/-- **The room on and to the right of the critical line.** If `σ ≥ 1/2` (`2·i = S + d`),
`i ≤ 4·S`, `j ≤ U·S` and `U² ≤ 127·(J+12)²`, then `fineRoom` holds with `e = S + 8·d`. -/
theorem fine_room_of_half (J S i j d U : PTm n)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (U*S))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((J+num 12)*(J+num 12)))) :
    Γ ⊢[PRAAx] le (num 256*(j*j)+(S+num 8*d)*(S+num 8*d)+num 14*((S+num 8*d)*S))
      (num 32*((S+num 8*d)*(S*anchor J))) := by
  have ea : Γ ⊢[PRAAx] anchor J ≐ num 1024*((J+num 12)*(J+num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have ea' := natEq ea
  have ed' := natEq ed
  have hJ : Γ ⊢[PRAAx] le (num 12) (J+num 12) := le_add_left (num 12) J
  have hJ2 := Common.mul_le_mul hJ hJ
  have hj2 := Common.mul_le_mul hj hj
  -- `d ≤ 7·S`
  have hd : Γ ⊢[PRAAx] le d (num 7*S) := by ipra_le 2 * sl hr with ed'
  -- `256j² ≤ 256U²S² ≤ 32512·S²·(J+12)²`, `e² + 14eS = 15S² + 128dS + 64d² ≤ 15S² + 576dS`,
  -- `32·e·S·anchor J = 32768·S²·(J+12)² + 262144·d·S·(J+12)²`
  ipra_le 256 * sl hj2 + 256 * 𝔞 S * 𝔞 S * sl hU + 256 * 𝔞 S * 𝔞 S * sl hJ2 +
      36849 * 𝔞 S * 𝔞 S + 64 * 𝔞 d * sl hd + 262144 * 𝔞 d * 𝔞 S * sl hJ2 +
      37748160 * 𝔞 d * 𝔞 S with 32 * (𝔞 S + 8 * 𝔞 d) * 𝔞 S * ea'

/-- `U ≤ 11·(J+12)` gives `U² ≤ 127·(J+12)²`. -/
theorem tall_of_eleven (J U : PTm n) (hU : Γ ⊢[PRAAx] le U (num 11*(J+num 12))) :
    Γ ⊢[PRAAx] le (U*U) (num 127*((J+num 12)*(J+num 12))) := by
  have h2 := Common.mul_le_mul hU hU
  ipra_le sl h2 + 6 * 𝔞 (J+num 12) * 𝔞 (J+num 12)

/-- **A vertex above the real axis with real part in `[1/2, 4]` and height at most `U`**,
`U² ≤ 127·(J+12)²`: `|c| ≤ (16·anchor J − 7)/16`. -/
theorem fine_vertex_bound (J S i j d U : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (U*S))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((J+num 12)*(J+num 12)))) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S zero i j) (monus (num 16*anchor J) (num 7))
      (num 16) :=
  fine_vertex_bound_exact J S i j (S+num 8*d) hS (fine_offset S i d ed) hr
    (fine_room_of_half J S i j d U ed hr hj hU)

/-- **A vertex below the real axis with real part in `[1/2, 4]` and depth at most `U`.** -/
theorem fine_mirror_bound (J S i j d U : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (ed : Γ ⊢[PRAAx] two*i ≐ S+d) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (U*S))
    (hU : Γ ⊢[PRAAx] le (U*U) (num 127*((J+num 12)*(J+num 12)))) :
    Γ ⊢[PRAAx] bounded (mirrorVertex J S i j) (monus (num 16*anchor J) (num 7)) (num 16) :=
  fine_mirror_bound_exact J S i j (S+num 8*d) hS (fine_offset S i d ed) hr
    (fine_room_of_half J S i j d U ed hr hj hU)

/-! ### The radii of the caps -/

/-- `(Rp·16 + 16)·8 ≤ innerNumerator J·(16·16)` for `Rp = 16·anchor J − 7` (an equality). -/
theorem fit_fine_principal (J : PTm n) :
    Γ ⊢[PRAAx] le ((monus (num 16*anchor J) (num 7)*num 16+num 16)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator J*(num 16*num 16)) := by
  unfold PrincipalRightUniformDerivative.innerNumerator
  ipra_le 0 with 128 * natEq (eq_add_of_le (seven_le_anchor (Γ := Γ) J)) -
    256 * natEq (eq_add_of_le (PrincipalTaylorActiveRadius.three_le_eight_anchor (Γ := Γ) J))

/-- `Rn·16 + 128 ≤ innerNumerator J·16` for `Rn = 8·(16·anchor J − 7)`. -/
theorem fit_fine_nonprincipal (J : PTm n) :
    Γ ⊢[PRAAx] le (num 8*monus (num 16*anchor J) (num 7)*num 16+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator J*num 16) := by
  have p7 : Γ ⊢[PRAAx] pw two (num 7) ≐ num 128 := pw_numeral 2 7
  have e7 := natEq p7
  have h2 : Γ ⊢[PRAAx] le two (pw two (num 7)*anchor J) := by
    ipra_le 128 * sl (anchor_positive (Γ := Γ) J) + 126 with 𝔞 (anchor J) * e7
  unfold RetainedTaylorDegreeBudget.innerNumerator RetainedTaylorDegreeBudget.blockSize
  ipra_le 736 with 16 * 𝔞 (anchor J) * e7 + 128 * natEq (eq_add_of_le (seven_le_anchor (Γ := Γ) J)) -
    16 * natEq (eq_add_of_le h2)

/-- The same point in the format of the inner disk of the nonprincipal tables. -/
theorem fine_inner (J x : PTm n)
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16)) :
    Γ ⊢[PRAAx] bounded x (num 8*monus (num 16*anchor J) (num 7)) (num 128) :=
  bounded_radius_mono x _ (num 16) _ (num 128) (by ipra_pos) (by ipra_pos) (by ipra_le!) hx

/-- `Rp ≤ 16·anchor J`. -/
theorem fine_radius_le (J : PTm n) :
    Γ ⊢[PRAAx] le (monus (num 16*anchor J) (num 7)) (num 16*anchor J) :=
  Common.monus_le_self _ _

#print axioms fine_vertex_bound_exact
#print axioms fine_mirror_bound_exact
#print axioms fine_room_of_half
#print axioms tall_of_eleven
#print axioms fine_vertex_bound
#print axioms fine_mirror_bound
#print axioms fit_fine_principal
#print axioms fit_fine_nonprincipal
#print axioms fine_inner

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionVertex
