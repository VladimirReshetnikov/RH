import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentMargin

/-!
# The margin on a vertical segment above ANY point of the real segment with `Re ≥ 1/2`

`VerticalSegmentMargin.vertical_margin` carries the margin of the product table
`P = characterTable q J k kp` up the vertical mesh `vertPoint J S a₁` (the chart points of
`σ + (i/S)·√−1`, `σ = a₁/S`) under the hypothesis `room`
(`4·Nm² + d² + 2·d·S ≤ 4·d·S·anchor J`, `d = 2·a₁ − S`), which fails at `σ = 1/2` and needs
`σ ≥ 1/2 + 1/2047` for the height `J + 12`. The cause is the position format in whole eighths
(row of `VerticalSegmentCut`).

Here the same margin is derived in the fine position format (`FinePositionMargin.
fine_margin_floor`, `FinePositionMesh.fine_vert_schema`): position over `Bp = 16`, disk
`|c| ≤ anchor J − 7/16`, caps of radius `1/16` (`Dc = 16`). The hypothesis `room` is replaced by

    `U² ≤ 127·(J+12)²`        (with `Nm ≤ U·S`, which was already a hypothesis),

a condition on the height only: every real part `1/2 ≤ σ ≤ 4` is admitted, the critical line
included.

## What changes in the constants (`Dc = 8` → `Dc = 16`)

* the closeness numerator is `closeNum (num 16) q J B = 2B + 16·M·2B²` (was `closeNum (num 8)`);
  it occurs in `hEkN : (count q + 1)·Ee ≤ Ek` and in the margin programs;
* the second-order loss per step is `8·16²·M^(count q+1)/S²` (four times larger), so the mesh
  bound is `2048·(U·(M^(count q + 1)·D·4^(U·(G+1)))) ≤ t` (was `512·…`);
* the margin programs in the antecedent of `twoSidedSchema` are
  `closedNum a D (transferNum … (closeNum (num 16) q J B) …) … (num 16) one S …` (was `num 8`);
* the conclusion is unchanged: `|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))`.

## Results

* `fine_unit_step_margin`: `fine_margin_floor` for ANY mesh program `c` with
  `finePointSchema c h (8·(16·anchor J − 7)) (16·anchor J − 7) 16` and ANY step with
  `|h| ≤ 1/S`, `32 ≤ S`;
* `fine_unit_step_margin_explicit`: the same with the mesh chosen (`S = 2·t·(G+1)`,
  `2048·(U·(M^(count q + 1)·D·4^(U·(G+1)))) ≤ t`, `Nm ≤ U·S`);
* `fine_vertical_margin`, `fine_mirror_margin`: the two vertical meshes, from the margin at the
  foot and `VerticalSegmentSchema.twoSidedSchema`; no `room`;
* `fine_vertical_margin_of_real`, `fine_mirror_margin_of_real`: the start margin in the
  conclusion format of `RealSegmentCut.real_segment_margin_explicit` at the index `j₀` of a real
  mesh `meshPoint J S₀ a₀`, for a vertical mesh `m` times finer: for every `j ≤ Nm`,

      `|P(c(j, x))| ≥ a/(D₀·2·4^(Gr+1)·2·4^(U·(G+1)))`;

* `fine_real_vertical_margin`: the real leg (`real_segment_margin_explicit`, unchanged: on the
  real axis `|c| = anchor J − σ ≤ anchor J − 1/2` and the format in eighths is exact) composed
  with the vertical leg.

Not proved here (explicit hypotheses): `q = succ (pred q)`, `550 ≤ k`, the success tag of the
principal split, positivity of the constants, `1 ≤ U`, the shape of the mesh (`eS`, `ht`,
`Nm ≤ U·S`, `2·a₁ = S + d`, `a₁ ≤ 4·S`), `U² ≤ 127·(J+12)²`, the start margin (resp. the margin
`foot` on the real mesh and the two equations of the foot; in `fine_real_vertical_margin` the
hypotheses of the real leg), the constant `B ≥ D·2·2^jj·M^(count q)`, the bounds of the
precision `Ek` (`2B ≤ Ek`, `(count q + 1)·Ee ≤ Ek`, `Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`), `1 ≤ Dn`,
`N ≤ G·Dn`, and `twoSidedSchema` (the analytic input: the bound of the modulus of the root sum
of the untwisted list of the model at the points of the vertical mesh, under the margins at the
earlier points).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionVertical

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyTable (value_congr)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable cap_positive)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (closeNum positivitySchema)
open RealSegmentChoice (choice_factor_positive choice_mesh_positive choice_rate
  choice_half_rate)
open RealSegmentCut (real_segment_margin_explicit)
open VerticalSegmentVertex (upStep downStep up_step_bounded down_step_bounded)
open VerticalSegmentMesh (vertPoint mirrorPoint vert_foot mirror_foot_at)
open VerticalSegmentSchema (twoSidedSchema positivity_up positivity_down)
open VerticalSegmentChoice (tall_factor_positive tall_steps)
open VerticalSegmentMargin (footDen foot_den_at foot_den_positive)
open FinePositionCaps (finePointSchema)
open FinePositionVertex (fit_fine_principal fit_fine_nonprincipal fine_radius_le)
open FinePositionMargin (fine_margin_floor)
open FinePositionMesh (fine_vert_schema fine_mirror_schema)
open FinePositionChoice (fine_factor fine_step_size fine_tall_loss)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Any mesh in the disk `|c| ≤ anchor J − 7/16` with a step of modulus at most `1/S` -/

/-- **The margin of the product of all tables along a mesh with steps of modulus at most `1/S`**
in the disk `|c| ≤ anchor J − 7/16` (caps of radius `1/16`), from the start margin and the
one-sided bound of the root sum. -/
theorem fine_unit_step_margin (c : PTm 2) (q J k kp a D Gn Gd B Ek S : PTm 1)
    (h Nm x j t jj : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x)) (h32 : Γ ⊢[PRAAx] le (num 32) (inst1 S x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (hh : Γ ⊢[PRAAx] bounded h one (inst1 S x))
    (points : Γ ⊢[PRAAx] finePointSchema c h (num 8*monus (num 16*anchor (inst1 J x)) (num 7))
      (monus (num 16*anchor (inst1 J x)) (num 7)) (num 16) Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 c zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two jj)*pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hNm : Γ ⊢[PRAAx] le Nm (t*jj))
    (hrate : Γ ⊢[PRAAx] lt
      (one*(succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 S x*inst1 Ek x))
      (inst1 S x*inst1 Ek x*inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le
      (two*(t*(one*(succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 S x*inst1 Ek x))))
      (inst1 S x*inst1 Ek x*inst1 Gd x))
    (loss : Γ ⊢[PRAAx] le
      (Nm*(num 8*(num 16*num 16*
        pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x))))*(one*one))*inst1 D x*
        (two*pw two jj))
      (inst1 a x*(inst1 S x*inst1 S x)))
    (pos : Γ ⊢[PRAAx] positivitySchema c
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn Gd)
        (transferDen S Ek Gd) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek Gd) S) q J k kp h (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 c j x)) (inst1 a x) (inst1 D x*(two*pw two jj)) := by
  have e16 : inst1 (num 16 : PTm 1) x = num 16 := by simp [inst1]
  have e1 : inst1 (one : PTm 1) x = one := by simp [inst1]
  exact fine_margin_floor c q J k kp a D Gn Gd (num 16) one S B Ek h
    (num 8*monus (num 16*anchor (inst1 J x)) (num 7))
    (monus (num 16*anchor (inst1 J x)) (num 7)) (num 16) Nm x j t jj hj hq hk hsp
    (by ipra_pos) (by rw [e16]; ipra_pos) hS (by rw [e1]; ipra_pos) hD hGd hEk hB ha
    (by rw [e1]; exact hh) (by rw [e16, e1]; ipra_le sl h32)
    (by rw [e16]; exact fit_fine_nonprincipal _) (by rw [e16]; exact fit_fine_principal _)
    (fine_radius_le _) points start hEk1 hEk2 hBfloor small
    hNm (by rw [e1]; exact hrate) (by rw [e1]; exact hG) (by rw [e16, e1]; exact loss) pos

/-- `1 ≤ S` for the explicit mesh. -/
theorem fine_mesh_positive (q J D Gn S : PTm 1) (x t U : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t) :
    Γ ⊢[PRAAx] le one (inst1 S x) :=
  choice_mesh_positive (inst1 Gn x) (inst1 S x) t eS
    (choice_factor_positive _ t
      (tall_factor_positive U _ hU
        (Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le (cap_positive _ _) _) hD) (by ipra_pos)))
      (fine_factor _ t ht))

/-- **The margin along a mesh of height `U` in the disk `|c| ≤ anchor J − 7/16`, with the mesh
chosen explicitly**: `|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))` at every mesh point, for
`S = 2·t·(G+1)`, `2048·(U·(M^(count q + 1)·D·4^(U·(G+1)))) ≤ t`, `Nm ≤ U·S`. -/
theorem fine_unit_step_margin_explicit (c : PTm 2) (q J k kp a D Gn B Ek S : PTm 1)
    (h Nm x j t U : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hh : Γ ⊢[PRAAx] bounded h one (inst1 S x))
    (points : Γ ⊢[PRAAx] finePointSchema c h (num 8*monus (num 16*anchor (inst1 J x)) (num 7))
      (monus (num 16*anchor (inst1 J x)) (num 7)) (num 16) Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 c zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (pos : Γ ⊢[PRAAx] positivitySchema c
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp h (inst1 Gn x) (inst1 S x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 c j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hX : Γ ⊢[PRAAx] le one
      (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le (cap_positive _ _) _) hD) (by ipra_pos)
  have hUX := tall_factor_positive U _ hU hX
  have ht1 := choice_factor_positive _ t hUX (fine_factor _ t ht)
  have hS := choice_mesh_positive (inst1 Gn x) (inst1 S x) t eS ht1
  exact fine_unit_step_margin c q J k kp a D Gn S B Ek S h Nm x j t (two*(U*succ (inst1 Gn x)))
    hj hq hk hsp hS (fine_step_size (inst1 Gn x) (inst1 S x) _ t eS hUX ht) hD hS hEk hB ha hh
    points start hEk1 hEk2 hBfloor small (tall_steps (inst1 Gn x) (inst1 S x) t Nm U eS hNmS)
    (choice_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) _ _ t eS ht1 hEk hEkN)
    (choice_half_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) _ _ t eS hEkN)
    (fine_tall_loss (inst1 Gn x) (inst1 S x) _ (inst1 D x) (inst1 a x) Nm t _ U eS ha hNmS ht) pos

/-! ### The two vertical meshes -/

/-- **The margin on the vertical mesh going up, for every real part in `[1/2, 4]`**, from the
margin at its foot and the two-sided bound of the root sum of the untwisted list of the model:
`|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))` for every `j ≤ Nm`. The height `U` is bounded by
`U² ≤ 127·(J+12)²`; there is no condition on the distance of the real part from `1/2`. -/
theorem fine_vertical_margin (q J k kp a D Gn B Ek S a1 : PTm 1) (Nm x j t U d N Dn : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hS := fine_mesh_positive q J D Gn S x t U hD hU eS ht
  exact fine_unit_step_margin_explicit (vertPoint J S a1) q J k kp a D Gn B Ek S
    (upStep (inst1 S x)) Nm x j t U hj hq hk hsp hD hEk hB ha hU eS ht hNmS (up_step_bounded _ hS)
    (fine_vert_schema J S a1 Nm x d U hS ed hr hNmS hUJ) start hEk1 hEk2 hBfloor small hEkN
    (positivity_up _ _ _ q J k kp hDn hS hN bounds)

/-- **The margin on the vertical mesh going down, for every real part in `[1/2, 4]`.** -/
theorem fine_mirror_margin (q J k kp a D Gn B Ek S a1 : PTm 1) (Nm x j t U d N Dn : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hS := fine_mesh_positive q J D Gn S x t U hD hU eS ht
  exact fine_unit_step_margin_explicit (mirrorPoint J S a1) q J k kp a D Gn B Ek S
    (downStep (inst1 S x)) Nm x j t U hj hq hk hsp hD hEk hB ha hU eS ht hNmS
    (down_step_bounded _ hS) (fine_mirror_schema J S a1 Nm x d U hS ed hr hNmS hUJ) start hEk1
    hEk2 hBfloor small hEkN (positivity_down _ _ _ q J k kp hDn hS hN bounds)

/-! ### The foot on the real mesh -/

/-- **The margin on the vertical mesh going up from a point of the real mesh, for every real
part in `[1/2, 4]`.** `foot` is the conclusion of `RealSegmentCut.real_segment_margin_explicit`
at the index `j₀` of the real mesh `meshPoint J S₀ a₀`; the vertical mesh is `m` times finer.
For every `j ≤ Nm`: `|P(c(j, x))| ≥ a/(D₀·2·4^(Gr+1)·2·4^(U·(G+1)))`. -/
theorem fine_vertical_margin_of_real (q J k kp a D0 Gr Gn B Ek S a1 S0 a0 : PTm 1)
    (Nm x j t U d N Dn j0 m : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x)) (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (foot : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) j0 x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) j x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have e := foot_den_at (n := n) D0 Gr x
  have res := fine_vertical_margin q J k kp a (footDen D0 Gr) Gn B Ek S a1 Nm x j t U d N Dn hj
    hq hk hsp (foot_den_positive D0 Gr x hD) hEk hB ha hU eS (by rw [e]; exact ht) hNmS ed hr hUJ
    (by rw [e]
        exact lower_congr
          (value_congr (.eqRefl _) (vert_foot J S a1 S0 a0 j0 m x hS0 hm eSm ea).eqSymm)
          (.eqRefl _) (.eqRefl _) foot)
    hEk1 hEk2 (by rw [e]; exact hBfloor) small hEkN hDn hN bounds
  rwa [e] at res

/-- **The margin on the vertical mesh going down from a point of the real mesh, for every real
part in `[1/2, 4]`.** -/
theorem fine_mirror_margin_of_real (q J k kp a D0 Gr Gn B Ek S a1 S0 a0 : PTm 1)
    (Nm x j t U d N Dn j0 m : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x)) (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (foot : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) j0 x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) j x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have e := foot_den_at (n := n) D0 Gr x
  have hS : Γ ⊢[PRAAx] le one (inst1 S x) :=
    fine_mesh_positive q J (footDen D0 Gr) Gn S x t U (foot_den_positive D0 Gr x hD) hU eS
      (by rw [e]; exact ht)
  have res := fine_mirror_margin q J k kp a (footDen D0 Gr) Gn B Ek S a1 Nm x j t U d N Dn hj hq
    hk hsp (foot_den_positive D0 Gr x hD) hEk hB ha hU eS (by rw [e]; exact ht) hNmS ed hr hUJ
    (by rw [e]
        exact lower_congr
          (value_congr (.eqRefl _)
            ((mirror_foot_at J S a1 x hS).eqTrans
              (vert_foot J S a1 S0 a0 j0 m x hS0 hm eSm ea)).eqSymm)
          (.eqRefl _) (.eqRefl _) foot)
    hEk1 hEk2 (by rw [e]; exact hBfloor) small hEkN hDn hN bounds
  rwa [e] at res

/-! ### The real leg and the vertical leg -/

/-- **The margin of the product of all tables at the points above a point of the real segment,
for every real part in `[1/2, 4]`**: `RealSegmentCut.real_segment_margin_explicit` (unchanged,
caps of radius `1/8`) composed with `fine_vertical_margin_of_real` (caps of radius `1/16`).
For every `j ≤ Nm`: `|P(vertPoint J S a₁ (j, x))| ≥ a/(D₀·2·4^(Gr+1)·2·4^(U·(G+1)))`. -/
theorem fine_real_vertical_margin
    (q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1)
    (Nm0 x j0 t0 Nm j t U d N Dn m : PTm n)
    -- common
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    -- the real leg
    (hj0 : Γ ⊢[PRAAx] le j0 Nm0)
    (hEkr : Γ ⊢[PRAAx] le one (inst1 Ekr x)) (hBr : Γ ⊢[PRAAx] le one (inst1 Br x))
    (eS0 : Γ ⊢[PRAAx] inst1 S0 x ≐ two*(t0*succ (inst1 Gr x)))
    (ht0 : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
        pw two (two*succ (inst1 Gr x)))) t0)
    (hNmS0 : Γ ⊢[PRAAx] le Nm0 (inst1 S0 x))
    (cut : Γ ⊢[PRAAx] le (inst1 S0 x+two*Nm0) (two*inst1 a0 x))
    (hr0 : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S0 x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) zero x)) (inst1 a x) (inst1 D0 x))
    (hEkr1 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 k x))))
    (hEkr2 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 kp x))))
    (hBfloor0 : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 Br x))
    (small0 : Γ ⊢[PRAAx] le (two*inst1 Br x) (inst1 Ekr x))
    (hEkN0 : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J Br) x)
      (inst1 Ekr x))
    (pos0 : Γ ⊢[PRAAx] positivitySchema (meshPoint J S0 a0)
      (closedNum a D0 (transferNum (succ (count q)) one S0 (closeNum (num 8) q J Br) Ekr Gr S0)
        (transferDen S0 Ekr S0) (num 8) one S0 (pw (charCap q J) (succ (count q))))
      (closedDen D0 (transferDen S0 Ekr S0) S0) q J k kp (radiusPoint one (inst1 S0 x))
      (inst1 Gr x) (inst1 S0 x) Nm0 x)
    -- the vertical leg
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) j x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x) :=
    choice_mesh_positive (inst1 Gr x) (inst1 S0 x) t0 eS0
      (choice_factor_positive _ t0
        (Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le (cap_positive _ _) _) hD) (by ipra_pos)) ht0)
  exact fine_vertical_margin_of_real q J k kp a D0 Gr Gn B Ek S a1 S0 a0 Nm x j t U d N Dn j0 m
    hj hq hk hsp hD hEk hB ha hU eS ht hNmS ed hr hUJ hS0 hm eSm ea
    (real_segment_margin_explicit q J k kp a D0 Gr Br Ekr S0 a0 Nm0 x j0 t0 hj0 hq hk hsp hD hEkr
      hBr ha eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0 hEkN0 pos0)
    hEk1 hEk2 hBfloor small hEkN hDn hN bounds

#print axioms fine_unit_step_margin
#print axioms fine_unit_step_margin_explicit
#print axioms fine_vertical_margin
#print axioms fine_mirror_margin
#print axioms fine_vertical_margin_of_real
#print axioms fine_mirror_margin_of_real
#print axioms fine_real_vertical_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionVertical
