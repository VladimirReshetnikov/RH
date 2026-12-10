import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSignPositive

/-!
# A margin of the product of the character tables against a small value of its principal factor

Notation. `P = characterTable q J k kp` is the product table of the `count q + 1` scheduled tables
of the characters modulo `q` (`MarginFamilyCharacterMargin`); its factor at the principal ordinal
`count q` is the table

    `T = PrincipalTaylorSplit.source q J (kp + 1)`

(`MarginFamilyCharacters.char_table_principal`). `M = charCap q J` is the common cap of the tables
on the disk of radius `1/Dc` about a canonical point `x` (`MarginFamilyCap.capBlocks`), and
`D′ = D·M^(count q)`.

## Results

* `principal_factor_lower`: `|P(x)| ≥ a/D` gives `|T(x)| ≥ a/D′` (the factor at the principal
  ordinal of `MarginFamilyCharacterMargin.character_factor_lower`, for an arbitrary cap radius
  `1/Dc`).
* `lower_small_absurd`: `|v| ≥ a/D`, `|w| ≤ A/W` and `|v − w| ≤ e/F` are contradictory when
  `(e·W + A·F)·D < a·F·W`, that is `A/W + e/F < a/D`.
* `margin_small_absurd` (**the join at one point**): `|P(x)| ≥ a/D` and `|T(x)| ≤ A/W` derive
  every formula when

      `A·D·M^(count q) < a·W`.

* `margin_small_absurd_near`: the same against a small value `|v| ≤ A/W` of ANY Gaussian rational
  `v` with `|T(x) − v| ≤ e/F` (a table of another stage, or the same table at another point),
  when `(e·W + A·F)·D′ < a·F·W`.
* `principal_value_near`: `|T(y) − T(x)| ≤ 8·Dc·M·e/F` for a canonical `y` with `|y − x| ≤ e/F`,
  `2·Dc·e ≤ F` (the Lipschitz bound `PrimeWindowNearOneVariation.difference_from_circle` of the
  principal table from its cap about `x`).
* `lower_transfer`: `|r| ≥ a/D`, `|r − t| ≤ E/G` and `2·E·D ≤ a·G` give `|t| ≥ a/(2·D)`.
* `principal_factor_near` (**the transfer of the margin of the factor to a nearby point**):
  `|P(x)| ≥ a/D`, `|y − x| ≤ e/F` and `2·8·Dc·M·e·D′ ≤ a·F` give `|T(y)| ≥ a/(2·D′)`. Only the
  caps about the mesh point `x` are used; none about `y`.
* `margin_small_absurd_point` (**the join at a point near a point with a margin**):
  `|P(x)| ≥ a/D`, `|y − x| ≤ e/F` and `|T(y)| ≤ A/W` derive every formula when

      `(8·Dc·M·e·W + A·F)·D·M^(count q) < a·F·W`,   that is   `A/W + 8·Dc·M·e/F < a/D′`.

All terms are arbitrary, in an arbitrary context.

Not proved here (explicit hypotheses): the caps `capBlocks … x 1 Dc (charCap q J)` of all tables
about `x` (`MarginFamilyCharacters.character_caps` gives them from the position of `x` in the two
inner disks; `RealSegmentVertex.real_caps` for `|x| ≤ anchor J − 1/2`, `Dc = 8`), `x` and `y`
canonical, the positivity of the denominators, the margin of the product, the small value, the
closeness, and the size inequality. No margin and no small value is derived in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FloorFromMarginFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (block)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (canonical evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_scale distance_symmetric
  norm_from_distance_same)
open GaussianRationalLowerWithError (lower_after_error)
open GeneratedExponentTables (count)
open ChartDictionaryAffine (centreCap)
open JoinNoGoOrder (lower_mono)
open PrimeWindowNearOneVariation (difference_from_circle)
open RealSignPositive (bounded_lower_absurd)
open FarRightSums (ordinals)
open MarginStepTaylor (circle_of_centre_cap)
open MarginFamilyTable (value_congr)
open MarginFamilyCap (capBlocks cap_at centre_cap_congr)
open MarginFamilyCharacters (charTableF charData charCap char_block char_table_principal)
open MarginFamilyCharacterMargin (characterTable cap_positive character_factor_lower)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The principal factor -/

/-- The principal ordinal is an index of the family. -/
theorem principal_index (q : PTm n) : Γ ⊢[PRAAx] lt (count q) (succ (count q)) :=
  Order.lt_succ_of_le (le_refl _)

/-- The factor of the family at the principal ordinal is the principal table. -/
theorem principal_block (q J k kp : PTm n) :
    Γ ⊢[PRAAx] block charTableF (ordinals (succ (count q)))
        (charData q J k kp) (count q) ≐ PrincipalTaylorSplit.source q J (succ kp) :=
  (char_block q J k kp (count q) (principal_index q)).eqTrans (char_table_principal q J k kp)

/-- **The cap of the principal table**, from the caps of the family. -/
theorem principal_cap (q J k kp x Dc : PTm n)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J)) :
    Γ ⊢[PRAAx] centreCap (PrincipalTaylorSplit.source q J (succ kp)) x one Dc (charCap q J) one :=
  centre_cap_congr x one Dc (charCap q J) one (principal_block q J k kp)
    (cap_at charTableF (ordinals (succ (count q))) (charData q J k kp) (succ (count q)) x one Dc
      (charCap q J) (count q) caps (principal_index q))

/-- **The margin of the principal table from the margin of the product**:
`|T(x)| ≥ a/(D·M^(count q))`. -/
theorem principal_factor_lower (q J k kp x Dc a D : PTm n)
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D) :
    Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ kp)) x) a
      (D * pw (charCap q J) (count q)) :=
  lower_congr (value_congr (principal_block q J k kp) (.eqRefl x)) (.eqRefl _) (.eqRefl _)
    (character_factor_lower q J k kp x Dc a D (count q) (principal_index q) hx hDc hD caps low)

/-- `1 ≤ D·M^(count q)`. -/
theorem factor_denominator_positive (q J D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (D * pw (charCap q J) (count q)) :=
  Common.one_le_mul _ _ hD (pw_one_le (cap_positive q J) _)

/-! ### A lower bound against an upper bound -/

/-- **A margin against a small value of a nearby value.** `|v| ≥ a/D`, `|w| ≤ A/W` and
`|v − w| ≤ e/F` are contradictory when `(e·W + A·F)·D < a·F·W`. -/
theorem lower_small_absurd (v w a D A W e F : PTm n) (φ : Fm PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hW : Γ ⊢[PRAAx] le one W) (hF : Γ ⊢[PRAAx] le one F)
    (low : Γ ⊢[PRAAx] lower v a D) (small : Γ ⊢[PRAAx] bounded w A W)
    (close : Γ ⊢[PRAAx] distanceBounded v w e F)
    (size : Γ ⊢[PRAAx] lt ((e*W+A*F)*D) (a*(F*W))) : Γ ⊢[PRAAx] φ :=
  have hFW : Γ ⊢[PRAAx] le one (F*W) := positive_product _ _ hF hW
  bounded_lower_absurd v (e*W+A*F) (F*W) a D φ hFW hD
    (norm_from_distance_same hFW (distance_radius_scale hF hW close)
      (bounded_radius_mono w A W (A*F) (F*W) hW hFW (le_of_eq_add (d := zero) (by ipra_ring))
        small))
    low size

/-- **Passing a margin to a nearby value.** `|r| ≥ a/D`, `|r − t| ≤ E/G` and `2·E·D ≤ a·G` give
`|t| ≥ a/(2·D)`. -/
theorem lower_transfer (r t a D E G : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E) (hG : Γ ⊢[PRAAx] le one G)
    (low : Γ ⊢[PRAAx] lower r a D) (close : Γ ⊢[PRAAx] distanceBounded r t E G)
    (room : Γ ⊢[PRAAx] le (two*(E*D)) (a*G)) :
    Γ ⊢[PRAAx] lower t a (two*D) := by
  have hDG : Γ ⊢[PRAAx] le one (D*G) := Common.one_le_mul _ _ hD hG
  have hY : Γ ⊢[PRAAx] le one (E*D) := Common.one_le_mul _ _ hE hD
  have hYa : Γ ⊢[PRAAx] le (E*D) (a*G) := by ipra_le sl room + 𝔞 (E*D)
  have eX' := natEq (eq_add_of_le hYa)
  have lowF : Γ ⊢[PRAAx] lower r (monus (a*G) (E*D)+E*D) (D*G) :=
    lower_mono _ a D _ (D*G) hD hDG low (by ipra_le 0 with 𝔞 D * eX')
  have err : Γ ⊢[PRAAx] distanceBounded r t (E*D) (D*G) :=
    distance_radius_mono _ _ _ G _ (D*G) hG hDG (le_of_eq_add (d := zero) (by ipra_ring)) close
  have lowY := lower_after_error _ _ _ _ (D*G) hY hDG lowF err
  exact lower_mono _ _ (D*G) a (two*D) hDG (Common.one_le_mul _ _ Common.one_le_two hD) lowY
    (by ipra_le 𝔞 D * sl room with 2 * 𝔞 D * eX')

/-! ### The join at one point -/

/-- **The join at one point.** A margin `|P(x)| ≥ a/D` of the product of the character tables and
a small value `|T(x)| ≤ A/W` of its principal factor at the same point derive every formula when
`A·D·M^(count q) < a·W`. -/
theorem margin_small_absurd (q J k kp x Dc a D A W : PTm n) (φ : Fm PTm n)
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (hW : Γ ⊢[PRAAx] le one W)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (small : Γ ⊢[PRAAx] bounded (evaluate (PrincipalTaylorSplit.source q J (succ kp)) x) A W)
    (size : Γ ⊢[PRAAx] lt (A*(D * pw (charCap q J) (count q))) (a*W)) : Γ ⊢[PRAAx] φ :=
  bounded_lower_absurd _ A W a (D * pw (charCap q J) (count q)) φ hW
    (factor_denominator_positive q J D hD) small
    (principal_factor_lower q J k kp x Dc a D hx hDc hD caps low) size

/-- **The join against a nearby value.** A margin `|P(x)| ≥ a/D` and a small value `|v| ≤ A/W`
of a Gaussian rational `v` with `|T(x) − v| ≤ e/F` derive every formula when
`(e·W + A·F)·D·M^(count q) < a·F·W`. -/
theorem margin_small_absurd_near (q J k kp x Dc a D v A W e F : PTm n) (φ : Fm PTm n)
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (hW : Γ ⊢[PRAAx] le one W) (hF : Γ ⊢[PRAAx] le one F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (small : Γ ⊢[PRAAx] bounded v A W)
    (close : Γ ⊢[PRAAx] distanceBounded (evaluate (PrincipalTaylorSplit.source q J (succ kp)) x) v
      e F)
    (size : Γ ⊢[PRAAx] lt ((e*W+A*F)*(D * pw (charCap q J) (count q))) (a*(F*W))) :
    Γ ⊢[PRAAx] φ :=
  lower_small_absurd _ v a (D * pw (charCap q J) (count q)) A W e F φ
    (factor_denominator_positive q J D hD) hW hF
    (principal_factor_lower q J k kp x Dc a D hx hDc hD caps low) small close size

/-! ### A point near a point with a margin -/

/-- **The principal table at a nearby point**: `|T(y) − T(x)| ≤ 8·Dc·M·e/F` for `|y − x| ≤ e/F`,
`2·Dc·e ≤ F`, from the cap `|T| ≤ M` on the disk of radius `1/Dc` about `x`. -/
theorem principal_value_near (q J kp x y Dc M e F : PTm n)
    (hx : Γ ⊢[PRAAx] canonical x) (hy : Γ ⊢[PRAAx] canonical y)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F)
    (near : Γ ⊢[PRAAx] distanceBounded y x e F) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (cap : Γ ⊢[PRAAx] centreCap (PrincipalTaylorSplit.source q J (succ kp)) x one Dc M one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (PrincipalTaylorSplit.source q J (succ kp)) y)
      (evaluate (PrincipalTaylorSplit.source q J (succ kp)) x) (num 8*(Dc*M)*e) F :=
  difference_from_circle _ _ x y Dc e F M (PrincipalTaylorSplit.source_length q J (succ kp))
    hx hy hDc hF near hhalf
    (circle_of_centre_cap _ _ x Dc M (PrincipalTaylorSplit.source_length q J (succ kp)) hDc cap)

/-- **The margin of the principal table at a point near a point where the product has a margin**:
`|T(y)| ≥ a/(2·D·M^(count q))` if `|y − x| ≤ e/F`, `2·Dc·e ≤ F` and
`2·8·Dc·M·e·D·M^(count q) ≤ a·F`. -/
theorem principal_factor_near (q J k kp x y Dc a D e F : PTm n)
    (hx : Γ ⊢[PRAAx] canonical x) (hy : Γ ⊢[PRAAx] canonical y)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (near : Γ ⊢[PRAAx] distanceBounded y x e F) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(Dc*charCap q J)*e)*(D * pw (charCap q J) (count q)))) (a*F)) :
    Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ kp)) y) a
      (two*(D * pw (charCap q J) (count q))) :=
  lower_transfer _ _ a (D * pw (charCap q J) (count q)) (num 8*(Dc*charCap q J)*e) F
    (factor_denominator_positive q J D hD)
    (Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_succ (num 7))
        (Common.one_le_mul _ _ hDc (cap_positive q J))) he) hF
    (principal_factor_lower q J k kp x Dc a D hx hDc hD caps low)
    (distance_symmetric _ _ _ F hF
      (principal_value_near q J kp x y Dc (charCap q J) e F hx hy hDc hF near hhalf
        (principal_cap q J k kp x Dc caps)))
    room

/-- **The join at a point near a point with a margin.** A margin `|P(x)| ≥ a/D` at `x`, a point
`y` with `|y − x| ≤ e/F` (`2·Dc·e ≤ F`) and a small value `|T(y)| ≤ A/W` derive every formula
when `(8·Dc·M·e·W + A·F)·D·M^(count q) < a·F·W`. -/
theorem margin_small_absurd_point (q J k kp x y Dc a D A W e F : PTm n) (φ : Fm PTm n)
    (hx : Γ ⊢[PRAAx] canonical x) (hy : Γ ⊢[PRAAx] canonical y)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (hW : Γ ⊢[PRAAx] le one W) (hF : Γ ⊢[PRAAx] le one F)
    (near : Γ ⊢[PRAAx] distanceBounded y x e F) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (small : Γ ⊢[PRAAx] bounded (evaluate (PrincipalTaylorSplit.source q J (succ kp)) y) A W)
    (size : Γ ⊢[PRAAx] lt
      (((num 8*(Dc*charCap q J)*e)*W+A*F)*(D * pw (charCap q J) (count q))) (a*(F*W))) :
    Γ ⊢[PRAAx] φ :=
  margin_small_absurd_near q J k kp x Dc a D _ A W (num 8*(Dc*charCap q J)*e) F φ hx hDc hD hW hF
    caps low small
    (distance_symmetric _ _ _ F hF
      (principal_value_near q J kp x y Dc (charCap q J) e F hx hy hDc hF near hhalf
        (principal_cap q J k kp x Dc caps)))
    size

#print axioms principal_factor_lower
#print axioms lower_small_absurd
#print axioms lower_transfer
#print axioms margin_small_absurd
#print axioms margin_small_absurd_near
#print axioms principal_value_near
#print axioms principal_factor_near
#print axioms margin_small_absurd_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FloorFromMarginFactor
