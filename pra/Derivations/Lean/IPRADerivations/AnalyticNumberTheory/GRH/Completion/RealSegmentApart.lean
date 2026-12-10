import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalCenter
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-!
# What a margin of the product gives at a point of the real segment, and between mesh points

Let `x` be a canonical chart point with `|x| ≤ (8·anchor J − 4)/8` (a real point with real part in
`[1/2, 4]`, `RealSegmentVertex.real_vertex_bound`), so that all `count q + 1` scheduled tables are
capped by `M = charCap q J` on the disk of radius `1/8` about `x` (`real_caps`), and let the
product table `P = characterTable q J k kp` have the margin `|P(x)| ≥ a/D`, `a ≥ 1`. Write
`D′ = D·M^(count q)`.

* `point_factor_nonprincipal`, `point_factor_principal`: every table has the margin `a/D′` at `x`;
* `point_apart_nonprincipal`: for `o < count q`, `550 ≤ k` and `2·D′ ≤ 2^(k+1)`, every root of the
  split of the nonprincipal table `o` (`ownRoots q o J k`) is at distance at least

      `1/(32·8·M·D′)`

  from `x` (`TubeMarksNodes.factorsApart`);
* `point_apart_principal`: the same for `PrincipalTaylorSplit.roots q J kp`, from the success tag
  of the principal split and `2·D′ ≤ 2^(kp+1)`;
* `between_margin`: if `y` is canonical and `|y − x| ≤ e/F` with `16·e ≤ F`, `e ≥ 1`, and
  `2·8·8·M^(count q + 1)·e·D ≤ a·F`, then `|P(y)| ≥ a/(2·D)`: the margin passes to the points
  between two mesh points with the loss of a factor two (the Lipschitz bound
  `PrimeWindowNearOneVariation.difference_from_circle` for the product table). If `y` is again a
  point with `|y| ≤ (8·anchor J − 4)/8`, the first four statements apply at `y` with `2·D` in
  place of `D`.

The distance `1/(32·8·M·D′)` depends on the margin, the cap and the number of characters only;
the stages enter through the lower bounds `2·D′ ≤ 2^(k+1)`, `2·D′ ≤ 2^(kp+1)` and `550 ≤ k`.

Not proved here (explicit hypotheses): `q = succ (pred q)`, the position of `x` (and of `y`),
the margin of the product at `x`, `1 ≤ a`, `1 ≤ D`, the stage conditions, the success tag of the
principal split, and in `between_margin` the two inequalities on `e/F`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length block)
open GaussianCoefficientNameBounds (unit)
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
open MarginFamilyTable (familyProduct family_length degreeSum value_congr)
open MarginFamilyCap (capBlocks family_cap)
open MarginFamilyApart (gap_of_room)
open MarginFamilyCharacters (charTableF charData charCap char_block char_table_nonprincipal
  char_table_principal character_nonempty)
open MarginFamilyCharacterMargin (characterTable cap_positive character_factor_lower
  character_apart_nonprincipal character_apart_principal)
open RealSegmentVertex (real_caps real_anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- A margin `a/D` with `a ≥ 1` is a margin `1/D`. -/
theorem unit_margin (v a D : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower v a D) : Γ ⊢[PRAAx] lower v one D :=
  lower_mono v a D one D hD hD low (Common.mul_le_mul ha (le_refl D))

/-! ### Every table -/

/-- **The margin of a nonprincipal table at a point of the real segment.** -/
theorem point_factor_nonprincipal (q J k kp x a D o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 8*anchor J) (num 4)) (num 8))
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D) :
    Γ ⊢[PRAAx] lower (evaluate (ownTable q o J k) x) a (D * pw (charCap q J) (count q)) :=
  have ho' : Γ ⊢[PRAAx] lt o (succ (count q)) := lt_of_lt_of_le ho (le_succ_self _)
  lower_congr
    (value_congr ((char_block q J k kp o ho').eqTrans (char_table_nonprincipal q o J k kp ho))
      (.eqRefl x))
    (.eqRefl _) (.eqRefl _)
    (character_factor_lower q J k kp x (num 8) a D o ho' hx (Common.one_le_succ (num 7)) hD
      (real_caps q J k kp x hq hxb) low)

/-- **The margin of the principal table at a point of the real segment.** -/
theorem point_factor_principal (q J k kp x a D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 8*anchor J) (num 4)) (num 8))
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D) :
    Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ kp)) x) a
      (D * pw (charCap q J) (count q)) :=
  have ho' : Γ ⊢[PRAAx] lt (count q) (succ (count q)) := Order.lt_succ_of_le (le_refl _)
  lower_congr
    (value_congr ((char_block q J k kp (count q) ho').eqTrans (char_table_principal q J k kp))
      (.eqRefl x))
    (.eqRefl _) (.eqRefl _)
    (character_factor_lower q J k kp x (num 8) a D (count q) ho' hx (Common.one_le_succ (num 7))
      hD (real_caps q J k kp x hq hxb) low)

/-! ### The roots of every split -/

theorem apart_denominator (M D' : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hD' : Γ ⊢[PRAAx] le one D') :
    (Γ ⊢[PRAAx] le one (num 32*(num 8*M)*D')) ∧
      (Γ ⊢[PRAAx] le (two*(num 8*one)) (num 32*(num 8*M)*D')) := by
  have hMD : Γ ⊢[PRAAx] le one (M*D') := Common.one_le_mul _ _ hM hD'
  exact ⟨by ipra_le 256 * sl hMD + 255, by ipra_le 256 * sl hMD + 240⟩

/-- **The roots of the split of a nonprincipal table are at distance at least
`1/(32·8·M·D·M^(count q))` from a point of the real segment where the product has the margin
`a/D`.** -/
theorem point_apart_nonprincipal (q J k kp x a D o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 8*anchor J) (num 4)) (num 8))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le (two*(D * pw (charCap q J) (count q))) (unit (succ k))) :
    Γ ⊢[PRAAx] factorsApart (ownRoots q o J k) x one
      (num 32*(num 8*charCap q J)*(D * pw (charCap q J) (count q))) := by
  have hM := cap_positive (Γ := Γ) q J
  have hD' : Γ ⊢[PRAAx] le one (D * pw (charCap q J) (count q)) :=
    Common.one_le_mul _ _ hD (pw_one_le hM _)
  have den := apart_denominator (charCap q J) (D * pw (charCap q J) (count q)) hM hD'
  exact character_apart_nonprincipal q J k kp x (num 8) one D o one
    (num 32*(num 8*charCap q J)*(D * pw (charCap q J) (count q))) hq ho
    (split_success q o J k (Common.one_le_of_pos hq) ho hk) hx (real_anchor J x hxb)
    (Common.one_le_succ (num 7)) den.1 hD den.2 (real_caps q J k kp x hq hxb)
    (unit_margin _ a D ha hD low)
    (gap_of_room (num 8) (charCap q J) (unit (succ k)) one (D * pw (charCap q J) (count q))
      (Common.one_le_succ (num 7)) hM hD' (le_congr (.eqRefl _) (one_mul _).eqSymm room))

/-- **The roots of the split of the principal table are at distance at least
`1/(32·8·M·D·M^(count q))` from a point of the real segment where the product has the margin
`a/D`.** -/
theorem point_apart_principal (q J k kp x a D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 8*anchor J) (num 4)) (num 8))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le (two*(D * pw (charCap q J) (count q))) (unit (succ kp))) :
    Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J kp) x one
      (num 32*(num 8*charCap q J)*(D * pw (charCap q J) (count q))) := by
  have hM := cap_positive (Γ := Γ) q J
  have hD' : Γ ⊢[PRAAx] le one (D * pw (charCap q J) (count q)) :=
    Common.one_le_mul _ _ hD (pw_one_le hM _)
  have den := apart_denominator (charCap q J) (D * pw (charCap q J) (count q)) hM hD'
  exact character_apart_principal q J k kp x (num 8) one D one
    (num 32*(num 8*charCap q J)*(D * pw (charCap q J) (count q))) hsp hx (real_anchor J x hxb)
    (Common.one_le_succ (num 7)) den.1 hD den.2 (real_caps q J k kp x hq hxb)
    (unit_margin _ a D ha hD low)
    (gap_of_room (num 8) (charCap q J) (unit (succ kp)) one (D * pw (charCap q J) (count q))
      (Common.one_le_succ (num 7)) hM hD' (le_congr (.eqRefl _) (one_mul _).eqSymm room))

/-! ### Between two mesh points -/

/-- **The margin of the product at a point near a point with a margin**: `|P(y)| ≥ a/(2·D)` if
`|y − x| ≤ e/F` and the Lipschitz loss `8·8·M^(count q + 1)·e/F` is at most half of `a/D`. -/
theorem between_margin (q J k kp x y a D e F : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 8*anchor J) (num 4)) (num 8))
    (hy : Γ ⊢[PRAAx] canonical y) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded y x e F) (hhalf : Γ ⊢[PRAAx] le (two*(num 8*e)) F)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le
      (two*(num 8*(num 8*pw (charCap q J) (succ (count q)))*e*D)) (a*F)) :
    Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) y) a (two*D) := by
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ (num 7)
  have hMN : Γ ⊢[PRAAx] le one (pw (charCap q J) (succ (count q))) :=
    pw_one_le (cap_positive q J) _
  have hDF : Γ ⊢[PRAAx] le one (D*F) := Common.one_le_mul _ _ hD hF
  have capP := family_cap charTableF (ordinals (succ (count q))) (charData q J k kp)
    (succ (count q)) x one (num 8) (charCap q J) (succ (count q)) (le_refl _)
    (character_nonempty q J k kp) (real_caps q J k kp x hq hxb)
  have lip : Γ ⊢[PRAAx] distanceBounded (evaluate (characterTable q J k kp) y)
      (evaluate (characterTable q J k kp) x)
      (num 8*(num 8*pw (charCap q J) (succ (count q)))*e) F :=
    difference_from_circle _ _ x y (num 8) e F (pw (charCap q J) (succ (count q)))
      (family_length charTableF (ordinals (succ (count q))) (charData q J k kp)
        (succ (count q))) hx hy h8 hF near hhalf
      (circle_of_centre_cap _ _ x (num 8) (pw (charCap q J) (succ (count q)))
        (family_length charTableF (ordinals (succ (count q))) (charData q J k kp)
          (succ (count q))) h8 capP)
  have hY : Γ ⊢[PRAAx] le one (num 8*(num 8*pw (charCap q J) (succ (count q)))*e*D) :=
    Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ h8 (Common.one_le_mul _ _ h8 hMN)) he) hD
  have hYa : Γ ⊢[PRAAx] le (num 8*(num 8*pw (charCap q J) (succ (count q)))*e*D) (a*F) := by
    ipra_le sl room + 𝔞 (num 8*(num 8*pw (charCap q J) (succ (count q)))*e*D)
  have eX' := natEq (eq_add_of_le hYa)
  have lowF : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x)
      (monus (a*F) (num 8*(num 8*pw (charCap q J) (succ (count q)))*e*D)+
        num 8*(num 8*pw (charCap q J) (succ (count q)))*e*D) (D*F) :=
    lower_mono _ a D _ (D*F) hD hDF low (by ipra_le 0 with 𝔞 D * eX')
  have err : Γ ⊢[PRAAx] distanceBounded (evaluate (characterTable q J k kp) x)
      (evaluate (characterTable q J k kp) y)
      (num 8*(num 8*pw (charCap q J) (succ (count q)))*e*D) (D*F) :=
    distance_radius_mono _ _ _ F _ (D*F) hF hDF (le_of_eq_add (d := zero) (by ipra_ring))
      (distance_symmetric _ _ _ F hF lip)
  have lowY := lower_after_error _ _ _ _ (D*F) hY hDF lowF err
  exact lower_mono _ _ (D*F) a (two*D) hDF (Common.one_le_mul _ _ Common.one_le_two hD) lowY
    (by ipra_le 𝔞 D * sl room with 2 * 𝔞 D * eX')

#print axioms point_factor_nonprincipal
#print axioms point_factor_principal
#print axioms point_apart_nonprincipal
#print axioms point_apart_principal
#print axioms between_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentApart
