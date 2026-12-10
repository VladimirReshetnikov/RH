import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentApart

/-!
# What a margin of the product gives at a point with `|x| ≤ anchor J − 7/16`

`RealSegmentApart` reads a margin of the product table `P = characterTable q J k kp` at a point
with `|x| ≤ (8·anchor J − 4)/8` (caps of radius `1/8`, `RealSegmentVertex.real_caps`). The
points of the vertical meshes in the fine position format (`FinePositionMesh`) lie in the larger
disk `|x| ≤ (16·anchor J − 7)/16`, where the caps have the radius `1/16`. The same statements
there, with `Dc = 16`; write `M = charCap q J`, `D′ = D·M^(count q)`.

* `fine_point_caps`: all `count q + 1` scheduled tables are capped by `M` on the disk of radius
  `1/16` about such a point (the `caps` of `HighStageRootsCut.RootCover` with `Dc = 16`);
  `fine_anchor`: such a point has `|x| ≤ anchor J`;
* `fine_factor_nonprincipal`, `fine_factor_principal`: every table has the margin `a/D′` at `x`;
* `fine_apart_nonprincipal`, `fine_apart_principal`: every root of the split of a table is at
  distance at least `1/(32·16·M·D′)` from `x` (under `550 ≤ k`, `2·D′ ≤ 2^(k+1)`, resp. the
  success tag of the principal split and `2·D′ ≤ 2^(kp+1)`);
* `fine_between_margin`: if `y` is canonical and `|y − x| ≤ e/F` with `32·e ≤ F`, `e ≥ 1`, and
  `2·8·16·M^(count q + 1)·e·D ≤ a·F`, then `|P(y)| ≥ a/(2·D)`.

Not proved here (explicit hypotheses): `q = succ (pred q)`, the position of `x`, the margin of
the product at `x`, `1 ≤ a`, `1 ≤ D`, the stage conditions, the success tag of the principal
split, and in `fine_between_margin` the two inequalities on `e/F`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionApart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalLowerWithError (lower_after_error)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open JoinNoGoOrder (lower_mono)
open PrimeWindowNearOneVariation (difference_from_circle)
open RetainedHorizontalNonprincipalCenter (split_success)
open TubeMarksNodes (factorsApart)
open FarRightSums (ownTable ownRoots ordinals)
open MarginStepTaylor (circle_of_centre_cap)
open MarginFamilyTable (family_length value_congr)
open MarginFamilyCap (family_cap capBlocks)
open MarginFamilyApart (gap_of_room)
open MarginFamilyCharacters (charTableF charData charCap char_block char_table_nonprincipal
  char_table_principal character_nonempty)
open MarginFamilyCharacterMargin (characterTable cap_positive character_factor_lower
  character_apart_nonprincipal character_apart_principal)
open RealSegmentApart (unit_margin)
open FinePositionCaps (fine_caps)
open FinePositionVertex (fit_fine_principal fit_fine_nonprincipal fine_inner fine_radius_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The caps and the anchor disk -/

/-- **The caps of the tables of all characters on the disk of radius `1/16` about a point with
`|x| ≤ anchor J − 7/16`.** -/
theorem fine_point_caps (q J k kp x : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16)) :
    Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one (num 16) (charCap q J) :=
  fine_caps q J k kp x (num 8*monus (num 16*anchor J) (num 7))
    (monus (num 16*anchor J) (num 7)) (num 16) (num 16) hq (by ipra_pos) (by ipra_pos)
    (fine_inner J x hx) (fit_fine_nonprincipal J) hx (fit_fine_principal J)

/-- A point with `|x| ≤ (16·anchor J − 7)/16` has `|x| ≤ anchor J`. -/
theorem fine_anchor (J x : PTm n)
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16)) :
    Γ ⊢[PRAAx] bounded x (anchor J) one :=
  bounded_radius_mono x _ (num 16) (anchor J) one (by ipra_pos) (le_refl one)
    (by ipra_le sl (fine_radius_le (Γ := Γ) J)) hx

/-! ### Every table -/

/-- **The margin of a nonprincipal table at a point with `|x| ≤ anchor J − 7/16`.** -/
theorem fine_factor_nonprincipal (q J k kp x a D o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D) :
    Γ ⊢[PRAAx] lower (evaluate (ownTable q o J k) x) a (D * pw (charCap q J) (count q)) :=
  have ho' : Γ ⊢[PRAAx] lt o (succ (count q)) := lt_of_lt_of_le ho (le_succ_self _)
  lower_congr
    (value_congr ((char_block q J k kp o ho').eqTrans (char_table_nonprincipal q o J k kp ho))
      (.eqRefl x))
    (.eqRefl _) (.eqRefl _)
    (character_factor_lower q J k kp x (num 16) a D o ho' hx (by ipra_pos) hD
      (fine_point_caps q J k kp x hq hxb) low)

/-- **The margin of the principal table at a point with `|x| ≤ anchor J − 7/16`.** -/
theorem fine_factor_principal (q J k kp x a D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D) :
    Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ kp)) x) a
      (D * pw (charCap q J) (count q)) :=
  have ho' : Γ ⊢[PRAAx] lt (count q) (succ (count q)) := Order.lt_succ_of_le (le_refl _)
  lower_congr
    (value_congr ((char_block q J k kp (count q) ho').eqTrans (char_table_principal q J k kp))
      (.eqRefl x))
    (.eqRefl _) (.eqRefl _)
    (character_factor_lower q J k kp x (num 16) a D (count q) ho' hx (by ipra_pos)
      hD (fine_point_caps q J k kp x hq hxb) low)

/-! ### The roots of every split -/

theorem fine_apart_denominator (M D' : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hD' : Γ ⊢[PRAAx] le one D') :
    (Γ ⊢[PRAAx] le one (num 32*(num 16*M)*D')) ∧
      (Γ ⊢[PRAAx] le (two*(num 16*one)) (num 32*(num 16*M)*D')) := by
  have : Γ ⊢[PRAAx] le one (M*D') := (by ipra_pos); exact ⟨by ipra_le!, by ipra_le!⟩

/-- **The roots of the split of a nonprincipal table are at distance at least
`1/(32·16·M·D·M^(count q))` from a point with `|x| ≤ anchor J − 7/16` where the product has the margin
`a/D`.** -/
theorem fine_apart_nonprincipal (q J k kp x a D o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le (two*(D * pw (charCap q J) (count q))) (unit (succ k))) :
    Γ ⊢[PRAAx] factorsApart (ownRoots q o J k) x one
      (num 32*(num 16*charCap q J)*(D * pw (charCap q J) (count q))) :=
  let hM := cap_positive (Γ := Γ) q J
  let hD' : Γ ⊢[PRAAx] le one (D * pw (charCap q J) (count q)) := by ipra_pos [hM]
  let den := fine_apart_denominator (charCap q J) (D * pw (charCap q J) (count q)) hM hD'
  character_apart_nonprincipal q J k kp x (num 16) one D o one
    (num 32*(num 16*charCap q J)*(D * pw (charCap q J) (count q))) hq ho
    (split_success q o J k (Common.one_le_of_pos hq) ho hk) hx (fine_anchor J x hxb)
    (by ipra_pos) den.1 hD den.2 (fine_point_caps q J k kp x hq hxb)
    (unit_margin _ a D ha hD low)
    (gap_of_room (num 16) (charCap q J) (unit (succ k)) one (D * pw (charCap q J) (count q))
      (by ipra_pos) hM hD' (by ipra_le!))

/-- **The roots of the split of the principal table are at distance at least
`1/(32·16·M·D·M^(count q))` from a point with `|x| ≤ anchor J − 7/16` where the product has the margin
`a/D`.** -/
theorem fine_apart_principal (q J k kp x a D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le (two*(D * pw (charCap q J) (count q))) (unit (succ kp))) :
    Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J kp) x one
      (num 32*(num 16*charCap q J)*(D * pw (charCap q J) (count q))) :=
  let hM := cap_positive (Γ := Γ) q J
  let hD' : Γ ⊢[PRAAx] le one (D * pw (charCap q J) (count q)) := by ipra_pos [hM]
  let den := fine_apart_denominator (charCap q J) (D * pw (charCap q J) (count q)) hM hD'
  character_apart_principal q J k kp x (num 16) one D one
    (num 32*(num 16*charCap q J)*(D * pw (charCap q J) (count q))) hsp hx (fine_anchor J x hxb)
    (by ipra_pos) den.1 hD den.2 (fine_point_caps q J k kp x hq hxb)
    (unit_margin _ a D ha hD low)
    (gap_of_room (num 16) (charCap q J) (unit (succ kp)) one (D * pw (charCap q J) (count q))
      (by ipra_pos) hM hD' (by ipra_le!))

/-! ### Between two mesh points -/

/-- **The margin of the product at a point near a point with a margin**: `|P(y)| ≥ a/(2·D)` if
`|y − x| ≤ e/F` and the Lipschitz loss `8·16·M^(count q + 1)·e/F` is at most half of `a/D`. -/
theorem fine_between_margin (q J k kp x y a D e F : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (hy : Γ ⊢[PRAAx] canonical y) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded y x e F) (hhalf : Γ ⊢[PRAAx] le (two*(num 16*e)) F)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le
      (two*(num 8*(num 16*pw (charCap q J) (succ (count q)))*e*D)) (a*F)) :
    Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) y) a (two*D) := by
  set Y := num 8*(num 16*pw (charCap q J) (succ (count q)))*e*D
  have hDF : Γ ⊢[PRAAx] le one (D*F) := by ipra_pos
  have eX' := natEq (eq_add_of_le (by ipra_le sl room + 𝔞 Y : Γ ⊢[PRAAx] le Y (a*F)))
  have hlen := family_length (Γ := Γ) charTableF (ordinals (succ (count q))) (charData q J k kp) (succ (count q))
  exact lower_mono _ _ (D*F) a (two*D) hDF (by ipra_pos)
    (lower_after_error _ _ (monus (a*F) Y) Y (D*F)
      (by dsimp only [Y]; ipra_pos [cap_positive (Γ := Γ) q J]) hDF
      (lower_mono _ a D _ (D*F) hD hDF low (by ipra_le 0 with 𝔞 D * eX'))
      (distance_radius_mono _ _ _ F Y (D*F) hF hDF (by dsimp only [Y]; ipra_le 0)
        (distance_symmetric _ _ _ F hF
          (difference_from_circle _ _ x y (num 16) e F (pw (charCap q J) (succ (count q))) hlen
            hx hy (by ipra_pos) hF near hhalf
            (circle_of_centre_cap _ _ x (num 16) (pw (charCap q J) (succ (count q))) hlen (by ipra_pos)
              (family_cap charTableF (ordinals (succ (count q))) (charData q J k kp) (succ (count q)) x one
                (num 16) (charCap q J) (succ (count q)) (le_refl _) (character_nonempty q J k kp)
                (fine_point_caps q J k kp x hq hxb)))))))
    (by ipra_le 𝔞 D * sl room with 2 * 𝔞 D * eX')

#print axioms fine_point_caps
#print axioms fine_factor_nonprincipal
#print axioms fine_factor_principal
#print axioms fine_apart_nonprincipal
#print axioms fine_apart_principal
#print axioms fine_between_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionApart
