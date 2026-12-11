import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentCut

/-!
# The modulus of the untwisted root sum at a point where the product of the tables has a margin

`PositivityBoundTwisted.twisted_bound_of_margin` bounds the twisted root sum from a margin of every
twisted table. Here the same is done for the UNTWISTED list of the model,

  `append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)`,

from a margin of the PRODUCT `P = characterTable q J k kp` of the tables of all characters modulo
`q`: the margin that the real segment itself supplies
(`RealSegmentCut.real_segment_margin_explicit`).

With `N = count q + 1` tables, the common cap `M = charCap q J` on `|w| ≤ 1/Dc` about a canonical
point `x`, `|x| ≤ anchor J`, and the margin `|P(x)| ≥ a/D`, `a ≥ 1`:

* the product is capped by `M^N` on the same disk (`MarginFamilyCap.family_cap`), so
  `|P'(x)| ≤ Dc·M^N` (`MarginStepTaylor.table_slope`) and `|P'(x)/P(x)| ≤ Dc·M^N·D/a`;
* `P'(x)/P(x)` is the sum of the logarithmic derivatives of the factors
  (`MarginFamilyFactor.family_log_of_margin`), which is within `N·Ee/Ek` of the root sum of the
  concatenated list (`RealSegmentClose.character_close_schema`,
  `MarginFamilyStep.family_log_against_roots`), `Ee = 2B + Dc·M·2B²`, `B ≥ D·M^(count q)/a` the
  reciprocal of the margin of one factor, `Ek` the common precision of the splits.

## Results

* `untwisted_bound_of_margin`: **`|Σ_u(x)| ≤ Dc·M^N·D/a + N·Ee/Ek`**, as
  `bounded (rootSum …) (untwistedNum q J Dc a D B Ek) (untwistedDen a Ek)`;
* `mesh_untwisted_bound`: the same at a point `j ≤ Nm` of the real mesh `meshPoint J S a₀`
  (`Dc = 8`; the position and the caps are those of `RealSegmentMesh.mesh_position`,
  `RealSegmentVertex.real_caps`);
* `real_segment_untwisted_bound`: **at every point `j ≤ Nm` of the real mesh, under the hypotheses
  of `real_segment_margin_explicit`**, with the margin `a/D′`, `D′ = D·2·4^(Gn+1)`;
* `real_segment_untwisted_explicit`: the same with the split error absorbed
  (`N·Ee ≤ Ek` is the hypothesis `hEkN` of `real_segment_margin_explicit`):

      `|Σ_u(c(j, x))| ≤ (8·M^N·D·2·4^(Gn+1) + a)/a ≤ 8·M^N·D·2·4^(Gn+1) + 1`.

The bound contains no root count, no bound `Mw` of the weights of the model, no separation of the
point from the roots, no degree and no precision of a continuation. It contains `Gn`, the constant
of the ONE-sided bound of the real segment, exponentially: it is a constant of the real leg that
is available only after the margin of the real leg, hence after `Gn` and the real mesh.

Not proved here (explicit hypotheses): those of `character_close_schema` (`q = succ (pred q)`,
`550 ≤ k`, the success tag of the principal split, the position of `x`, the caps, the product
margin, `D·M^(count q) ≤ a·B`, `2B ≤ Ek`, `Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`), `1 ≤ a`, and in the
statements on the real segment all hypotheses of `real_segment_margin_explicit`, among them the
positivity schema.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalMetric (bounded)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianReconstructionRoots (norm_from_distance)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open FarRightSums (ordinals untwistedRoots)
open MarginStepClosedForm (closedNum closedDen)
open MarginStepTaylor (table_slope)
open MarginFamilyTable (familyProduct family_length degreeSum)
open MarginFamilyCap (capBlocks family_cap)
open MarginFamilyFactor (family_log_of_margin)
open MarginFamilyStep (family_log_against_roots)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyCharacters (charTableF charRootsF charData charCap character_nonempty
  character_degree)
open MarginFamilyCharacterMargin (characterTable characterRoots cap_positive)
open RealSegmentRoots (character_root_sum_model)
open RealSegmentClose (character_close_schema)
open RealSegmentVertex (real_caps real_anchor)
open RealSegmentMesh (meshPoint mesh_position)
open RealSegmentMargin (closeNum close_num_at positivitySchema)
open RealSegmentChoice (choice_factor_positive choice_mesh_positive)
open RealSegmentCut (real_segment_margin_explicit)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-! ### The constants -/

/-- The numerator of `Dc·M^N·D/a + N·(2B + Dc·M·2B²)/Ek`, `M = charCap q J`, `N = count q + 1`. -/
abbrev untwistedNum (q J Dc a D B Ek : PTm n) : PTm n :=
  Dc*pw (charCap q J) (succ (count q))*D*Ek+
    succ (count q)*(two*B+(Dc*charCap q J)*(two*B*B))*a

/-- The denominator of the bound of the untwisted root sum. -/
abbrev untwistedDen (a Ek : PTm n) : PTm n := a*Ek

/-! ### One point -/

/-- **The logarithmic derivative of the product of the tables at a point with a margin**:
`|P'(x)/P(x)| ≤ Dc·M^N·D/a`. -/
theorem product_log_bounded (q J k kp x Dc a D : PTm n)
    (hDc : Γ ⊢[PRAAx] le one Dc) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D) :
    Γ ⊢[PRAAx] bounded
      (quotient (deriv (characterTable q J k kp) x) (evaluate (characterTable q J k kp) x))
      (Dc*pw (charCap q J) (succ (count q))*D) (one*a) :=
  bounded_product _ _ (Dc*pw (charCap q J) (succ (count q))) one D a (le_refl one) ha
    (table_slope (familyProduct charTableF (ordinals (succ (count q))) (charData q J k kp)
        (succ (count q)))
      (degreeSum charTableF (ordinals (succ (count q))) (charData q J k kp) (succ (count q))) x Dc
      (pw (charCap q J) (succ (count q))) (family_length charTableF _ _ _)
      (character_degree q J k kp) hDc
      (family_cap charTableF _ _ (succ (count q)) x one Dc (charCap q J) (succ (count q))
        (le_refl _) (character_nonempty q J k kp) caps))
    (inverse_bound _ a D ha hD low)

/-- **The untwisted root sum from a margin of the product of the tables of all characters.**
`|Σ_u(x)| ≤ Dc·M^N·D/a + N·(2B + Dc·M·2B²)/Ek`. -/
theorem untwisted_bound_of_margin (q J k kp x Dc a D B Ek : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B)
    (hEk : Γ ⊢[PRAAx] le one Ek) (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k)))
    (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ kp)))
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (floor : Γ ⊢[PRAAx] le (D * pw (charCap q J) (count q)) (a*B))
    (small : Γ ⊢[PRAAx] le (two*B) Ek) :
    Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))) x)
      (untwistedNum q J Dc a D B Ek) (untwistedDen a Ek) := by
  have d1 := family_log_against_roots charTableF charRootsF (ordinals (succ (count q)))
    (charData q J k kp) (succ (count q)) x (two*B+(Dc*charCap q J)*(two*B*B)) Ek hEk
    (character_close_schema q J k kp x Dc a D B Ek hq hk hsp hx hxρ hDc hD hB hEk hEk1 hEk2 caps
      low floor small)
  have eq := family_log_of_margin charTableF (ordinals (succ (count q))) (charData q J k kp)
    (succ (count q)) x one Dc (charCap q J) a D (character_nonempty q J k kp) caps hx hDc
    (cap_positive q J) ha hD low
  have bs := bound_congr eq (.eqRefl _) (.eqRefl _)
    (product_log_bounded q J k kp x Dc a D hDc ha hD caps low)
  exact bound_congr (character_root_sum_model q J k kp x) (by ipra_ring) (by ipra_ring)
    (norm_from_distance _ _ _ Ek _ (one*a) hEk (by ipra_pos)
      (distance_symmetric _ _ _ _ hEk d1) bs)

/-! ### The real mesh -/

/-- **The untwisted root sum at a point of the real mesh with a margin.** -/
theorem mesh_untwisted_bound (J S a0 : PTm 1) (q k kp a D B Ek Nm x j : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q (inst1 J x) kp ≐ one)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hEk : Γ ⊢[PRAAx] le one Ek) (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k)))
    (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ kp)))
    (low : Γ ⊢[PRAAx] lower
      (evaluate (characterTable q (inst1 J x) k kp) (inst2 (meshPoint J S a0) j x)) a D)
    (floor : Γ ⊢[PRAAx] le (D * pw (charCap q (inst1 J x)) (count q)) (a*B))
    (small : Γ ⊢[PRAAx] le (two*B) Ek) :
    Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots q (inst1 J x) k) (PrincipalTaylorSplit.roots q (inst1 J x) kp))
        (length (append (untwistedRoots q (inst1 J x) k)
          (PrincipalTaylorSplit.roots q (inst1 J x) kp)))
        (inst2 (meshPoint J S a0) j x))
      (untwistedNum q (inst1 J x) (num 8) a D B Ek) (untwistedDen a Ek) :=
  have pos := mesh_position J S a0 Nm j x hS cut hr hj
  untwisted_bound_of_margin q (inst1 J x) k kp _ (num 8) a D B Ek hq hk hsp pos.andE₁
    (real_anchor _ _ pos.andE₂) (by ipra_pos) ha hD hB hEk hEk1 hEk2
    (real_caps q (inst1 J x) k kp _ hq pos.andE₂) low floor small

/-- **The untwisted root sum at every point of the real mesh**, under the hypotheses of
`RealSegmentCut.real_segment_margin_explicit`: the margin is `a/(D·2·4^(Gn+1))`. -/
theorem real_segment_untwisted_bound (q J k kp a D Gn B Ek S a0 : PTm 1) (Nm x j t : PTm n)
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
    (pos : Γ ⊢[PRAAx] positivitySchema (meshPoint J S a0)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp (radiusPoint one (inst1 S x)) (inst1 Gn x)
      (inst1 S x) Nm x) :
    Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
          (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
        (length (append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
          (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x))))
        (inst2 (meshPoint J S a0) j x))
      (untwistedNum (inst1 q x) (inst1 J x) (num 8) (inst1 a x)
        (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))) (inst1 B x) (inst1 Ek x))
      (untwistedDen (inst1 a x) (inst1 Ek x)) := by
  have hX : Γ ⊢[PRAAx] le one
      (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*succ (inst1 Gn x))) := by
    ipra_pos [cap_positive (Γ := Γ) (inst1 q x) (inst1 J x)]
  have hS := choice_mesh_positive (inst1 Gn x) (inst1 S x) t eS (choice_factor_positive _ t hX ht)
  exact mesh_untwisted_bound J S a0 (inst1 q x) (inst1 k x) (inst1 kp x) (inst1 a x)
    (inst1 D x*(two*pw two (two*succ (inst1 Gn x)))) (inst1 B x) (inst1 Ek x) Nm x j hj hq hk hsp
    hS cut hr ha (by ipra_pos) hB hEk hEk1 hEk2
    (real_segment_margin_explicit q J k kp a D Gn B Ek S a0 Nm x j t hj hq hk hsp hD hEk hB ha eS
      ht hNmS cut hr start hEk1 hEk2 hBfloor small hEkN pos)
    (by ipra_le sl hBfloor + sl ha * 𝔞 (inst1 B x)) small

/-- **The untwisted root sum at every point of the real mesh, with the split error absorbed**:
`|Σ_u(c(j, x))| ≤ (8·M^N·D·2·4^(Gn+1) + a)/a`. -/
theorem real_segment_untwisted_explicit (q J k kp a D Gn B Ek S a0 : PTm 1) (Nm x j t : PTm n)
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
    (pos : Γ ⊢[PRAAx] positivitySchema (meshPoint J S a0)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q J k kp (radiusPoint one (inst1 S x)) (inst1 Gn x)
      (inst1 S x) Nm x) :
    Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
          (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
        (length (append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
          (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x))))
        (inst2 (meshPoint J S a0) j x))
      (num 8*pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D x*(two*pw two (two*succ (inst1 Gn x))))+inst1 a x)
      (inst1 a x) := by
  have e8 : inst1 (num 8 : PTm 1) x = num 8 := by simp [inst1]
  have hN := hEkN
  rw [close_num_at, e8] at hN
  have hEka : Γ ⊢[PRAAx] le one (untwistedDen (inst1 a x) (inst1 Ek x)) := by ipra_pos
  exact bounded_radius_mono _ _ _ _ _ hEka ha
    (by ipra_le sl hN * 𝔞 (inst1 a x) * 𝔞 (inst1 a x))
    (real_segment_untwisted_bound q J k kp a D Gn B Ek S a0 Nm x j t hj hq hk hsp hD hEk hB ha eS
      ht hNmS cut hr start hEk1 hEk2 hBfloor small hEkN pos)

#print axioms product_log_bounded
#print axioms untwisted_bound_of_margin
#print axioms mesh_untwisted_bound
#print axioms real_segment_untwisted_bound
#print axioms real_segment_untwisted_explicit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedMargin
