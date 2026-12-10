import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentPositivitySchema
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentCut

/-!
# The margin on the real segment from per-mesh-point one-sided bounds of the root sums

Setting of `RealSegmentCut.real_segment_margin_explicit`: the product table
`P = characterTable q J k kp`, the mesh `c(i, x) = meshPoint J S a₀ (i, x)` (the chart points of
the real points `(a₀ − i)/S`), the step `h = radiusPoint 1 S`, the one-sided bound in the form
`Gn/S`, `S = 2·t·(Gn+1)`, `512·M^(count q + 1)·D·4^(Gn+1) ≤ t`, `Nm ≤ S`.

The hypothesis `pos` (`RealSegmentMargin.positivitySchema`) of that theorem is replaced by the
per-mesh-point bounds of `SegmentPositivitySchema`, with the margin programs `μ`, `δ` of the
closed form (`closedNum …`, `closedDen …`, the ones `real_segment_margin_explicit` uses):

* `real_segment_margin_bounds`: from `boundSchema (meshPoint J S a₀) St μ δ q J k kp Num Den Btn
  Btd Nm x` (for every `i < Nm`, under the margins `|P(c(j, x))| ≥ μ(j, x)/δ(j, x)` at all
  `j ≤ i`: `re Σ_u(c(i, x)) ≤ re St(i, x) + Num/Den` and `|St(i, x)| ≤ Btn/Btd`) and

      `Num·Btd + Btn·Den ≤ Gn·(Den·Btd)`      (`G₀ = Btn/Btd + Num/Den ≤ Gn`),

  for every `j ≤ Nm`: `|P(c(j, x))| ≥ a/(D·2·4^(Gn+1))`;
* `real_segment_margin_model`: the same from `modelSchema` (the form supplied by a continuation
  that ends at the mesh point: lists `Ru(i, x)`, `Rt(i, x)` and last centre `z(i, x)` with
  `Ru(i, x) ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)`,
  `z(i, x) ≐ c(i, x)`, the one-sided bound in the format of
  `PositivityBoundHeaded.headed_centre_upper` and `|rootSum Rt(i, x) z(i, x)| ≤ Btn/Btd`);
* `row_ceiling_at`, `real_segment_margin_ceiling`: `real_segment_margin_bounds` for the program
  `Gn = rowCeiling Num Den Btn Btd = ⌊G₀⌋ + 1` of the datum (`Num`, `Den`, `Btn`, `Btd` programs
  of the datum), with no inequality between `Gn` and `G₀` left.

Not proved here (explicit hypotheses): all hypotheses of `real_segment_margin_explicit` other
than `pos`; positivity of `Den`, `Btd`; `G₀ ≤ Gn` (discharged in `real_segment_margin_ceiling`);
and `boundSchema` (resp. `modelSchema`): the one-sided bound of the untwisted root sum and the
bound of the twisted root sum at every mesh point, with constants independent of the mesh point.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentPositivityCut

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable cap_positive)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (closeNum)
open RealSegmentChoice (choice_factor_positive choice_mesh_positive)
open RealSegmentCut (real_segment_margin_explicit)
open SegmentPositivityStage (rowCeiling subst_rowCeiling row_ceiling_bound)
open SegmentPositivitySchema (boundSchema modelSchema twistedSum bound_schema_of_model
  positivity_schema_mesh)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `1 ≤ S` for the explicit mesh `S = 2·t·(Gn+1)`, `512·M^(count q + 1)·D·4^(Gn+1) ≤ t`. -/
theorem mesh_positive (q J D Gn S : PTm 1) (x t : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*succ (inst1 Gn x)))) t) :
    Γ ⊢[PRAAx] le one (inst1 S x) :=
  choice_mesh_positive (inst1 Gn x) (inst1 S x) t eS
    (choice_factor_positive _ t
      (Common.one_le_mul _ _
        (Common.one_le_mul _ _ (pw_one_le (cap_positive (inst1 q x) (inst1 J x)) _) hD)
        (pw_one_le Common.one_le_two _)) ht)

/-- **The margin on the real mesh from the per-mesh-point bounds**:
`|P(c(j, x))| ≥ a/(D·2·4^(Gn+1))` at every mesh point, from `boundSchema` and
`Btn/Btd + Num/Den ≤ Gn`. -/
theorem real_segment_margin_bounds (q J k kp a D Gn B Ek S a0 : PTm 1) (St : PTm 2)
    (Nm x j t Num Den Btn Btd : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*succ (inst1 Gn x)))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDen : Γ ⊢[PRAAx] le one Den) (hBt : Γ ⊢[PRAAx] le one Btd)
    (hG : Γ ⊢[PRAAx] le (Num*Btd+Btn*Den) (inst1 Gn x*(Den*Btd)))
    (bounds : Γ ⊢[PRAAx] boundSchema (meshPoint J S a0) St
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp Num Den Btn Btd Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))) :=
  real_segment_margin_explicit q J k kp a D Gn B Ek S a0 Nm x j t hj hq hk hsp hD hEk hB ha eS ht
    hNmS cut hr start hEk1 hEk2 hBfloor small hEkN
    (positivity_schema_mesh (meshPoint J S a0) St _ _ q J k kp
      (mesh_positive q J D Gn S x t hD eS ht) hDen hBt hG bounds)

/-- **The margin on the real mesh from the bounds supplied by continuations that end at the mesh
points** (`modelSchema`). -/
theorem real_segment_margin_model (q J k kp a D Gn B Ek S a0 : PTm 1) (Ru Rt z : PTm 2)
    (Nm x j t Num Den Btn Btd : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*succ (inst1 Gn x)))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDen : Γ ⊢[PRAAx] le one Den) (hBt : Γ ⊢[PRAAx] le one Btd)
    (hG : Γ ⊢[PRAAx] le (Num*Btd+Btn*Den) (inst1 Gn x*(Den*Btd)))
    (model : Γ ⊢[PRAAx] modelSchema (meshPoint J S a0) Ru Rt z
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp Num Den Btn Btd Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))) :=
  real_segment_margin_bounds q J k kp a D Gn B Ek S a0 (twistedSum Rt z) Nm x j t Num Den Btn Btd
    hj hq hk hsp hD hEk hB ha eS ht hNmS cut hr start hEk1 hEk2 hBfloor small hEkN hDen hBt hG
    (bound_schema_of_model (meshPoint J S a0) Ru Rt z _ _ q J k kp model)

/-- The value of the program `rowCeiling Num Den Btn Btd` at the datum. -/
theorem row_ceiling_at (Num Den Btn Btd : PTm 1) (x : PTm n) :
    inst1 (rowCeiling Num Den Btn Btd) x =
      rowCeiling (inst1 Num x) (inst1 Den x) (inst1 Btn x) (inst1 Btd x) := by
  simp [inst1, subst_rowCeiling]

/-- **The margin on the real mesh with the bound `Gn = ⌊Btn/Btd + Num/Den⌋ + 1` computed from the
constants of the per-mesh-point bounds.** -/
theorem real_segment_margin_ceiling (q J k kp a D B Ek S a0 Num Den Btn Btd : PTm 1) (St : PTm 2)
    (Nm x j t : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 (rowCeiling Num Den Btn Btd) x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*succ (inst1 (rowCeiling Num Den Btn Btd) x)))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) zero x)) (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*succ (inst1 (rowCeiling Num Den Btn Btd) x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDen : Γ ⊢[PRAAx] le one (inst1 Den x)) (hBt : Γ ⊢[PRAAx] le one (inst1 Btd x))
    (bounds : Γ ⊢[PRAAx] boundSchema (meshPoint J S a0) St
      (closedNum a D
        (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek
          (rowCeiling Num Den Btn Btd) S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp (inst1 Num x) (inst1 Den x) (inst1 Btn x)
      (inst1 Btd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S a0) j x)) (inst1 a x)
      (inst1 D x*(two*pw two (two*succ (inst1 (rowCeiling Num Den Btn Btd) x)))) :=
  real_segment_margin_bounds q J k kp a D (rowCeiling Num Den Btn Btd) B Ek S a0 St Nm x j t
    (inst1 Num x) (inst1 Den x) (inst1 Btn x) (inst1 Btd x) hj hq hk hsp hD hEk hB ha eS ht hNmS
    cut hr start hEk1 hEk2 hBfloor small hEkN hDen hBt
    (by rw [row_ceiling_at]; exact row_ceiling_bound _ _ _ _ hDen hBt) bounds

#print axioms real_segment_margin_bounds
#print axioms real_segment_margin_model
#print axioms real_segment_margin_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentPositivityCut
