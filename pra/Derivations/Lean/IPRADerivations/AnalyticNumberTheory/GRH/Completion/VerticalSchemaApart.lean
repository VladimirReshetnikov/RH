import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionVertical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverSchema
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaLists

/-!
# The untwisted list of the model is away from every point of a vertical mesh with margins

Notation of `VerticalSegmentSchema`: the product table `P = characterTable q J k kp` of the
`count q + 1` scheduled tables of the characters modulo `q`, the untwisted list
`L = append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)` of the model, a mesh
program `c`, and the antecedent `allBelow (tableValue (familyTable …) c) μ δ i x` of
`twoSidedSchema` (the margins `|P(c(j, x))| ≥ μ(j, x)/δ(j, x)` at all `j ≤ i`). Write
`M = charCap q J`.

`PoleSumChart.polarApart rb r0 Ru Rt z e F` is the conjunction of `factorsApart Rt z e F`,
`factorsApart Ru z e F`, `|z − rb| ≥ e/F`, `|z − r0| ≥ e/F`. This module derives the second
conjunct for `Ru ≐ L` at the points of the mesh from the margins.

## Results (arbitrary terms, arbitrary context)

* (`VerticalSchemaLists`: `apart_congr`, `apart_mono`, `apart_append`, `fold_apart`:
  `factorsApart` of a concatenated family from `factorsApart` of its blocks;)
* `untwisted_list_apart`, `model_list_apart`: **at a canonical point `x` with
  `|x| ≤ anchor J − 7/16` and `|P(x)| ≥ a/D`, `a ≥ 1`, every entry of `L` is at distance at least
  `1/(32·16·M·D·M^(count q))` from `x`**, under `550 ≤ k`, the success tag of the principal split,
  `2·D·M^(count q) ≤ 2^(k+1)` and `≤ 2^(kp+1)` (`FinePositionApart.fine_apart_nonprincipal`,
  `fine_apart_principal` for every table, and `RealSegmentRoots`: the family's list is `L`);
* `fine_mesh_floor`: for the closed-form margin programs of `FinePositionVertical` (`Dc = 16`,
  mesh `S = 2·t·(G+1)`, `2048·(U·(M^(count q+1)·D·4^(U·(G+1)))) ≤ t`, `Nm ≤ U·S`), the antecedent
  `allBelow … i x` gives `|P(c(j, x))| ≥ a/(D·2·4^(U·(G+1)))` at every `j ≤ i ≤ Nm` (any mesh
  program `c`);
* `apartAt`, `pathApart Ru c e F T x`: `factorsApart Ru(x) (c(j, x)) e F` for every `j ≤ T`;
  `path_apart_at`, `path_apart_mono`, `path_apart_restrict`;
* `sepDen`: the denominator `F₀ = 32·(16·M)·(D·2·4^(U·(G+1))·M^(count q))` of the separation;
* `vert_path_apart`, `mirror_path_apart`: **`pathApart Ru c 1 F₀ i x` on the two vertical meshes
  `c = vertPoint J S a₁`, `mirrorPoint J S a₁`, from `allBelow … i x`, `i ≤ Nm`** and
  `Ru(x) ≐ L`: every centre `j ≤ i` of the path along the mesh is at distance at least `1/F₀` from
  every entry of the untwisted list of the model. The distance depends on the margin only through
  the floor `a/(D·2·4^(U·(G+1)))` of the consumer, hence is the same at all mesh points.

Not proved here (explicit hypotheses): the hypotheses of `FinePositionVertical.
fine_vertical_margin` on the mesh and the constants (`q = succ (pred q)`, `550 ≤ k`, the success
tag, positivity, `eS`, `ht`, `Nm ≤ U·S`, `2·a₁ = S + d`, `a₁ ≤ 4·S`, `U² ≤ 127·(J+12)²`,
`B ≥ D·2·4^(U·(G+1))·M^(count q)`, `2B ≤ Ek`, `Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`,
`(count q + 1)·Ee ≤ Ek`), and the identification `Ru(x) ≐ L`. Nothing is said about the twisted
list, the barrier point or `r0`: the other three conjuncts of `polarApart` are not derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append fold subst_fold
  block subst_block)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open JoinNoGoOrder (lower_mono)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open VerticalSchemaLists (apart_congr apart_mono apart_append blocksApart fold_apart)
open FarRightSums (ordinals levelData subst_levelData rootsF untwistedRoots untwisted_block)
open MarginStepInduction (allBelow all_below_at)
open MarginStepPropagation (tableValue)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (familyTable transferNum transferDen)
open MarginFamilyCharacters (charTableF charData charCap subst_charCap subst_ordinals)
open MarginFamilyCharacterMargin (characterTable cap_positive)
open RealSegmentPower (floor_lower)
open RealSegmentMargin (closeNum margin_elim)
open RealSegmentChoice (choice_factor_positive choice_mesh_positive choice_rate choice_half_rate)
open VerticalSegmentChoice (tall_factor_positive tall_steps)
open VerticalSegmentMesh (vertPoint mirrorPoint)
open FinePositionChoice (fine_factor fine_tall_loss)
open FinePositionMesh (fine_vert_position fine_mirror_position)
open FinePositionApart (fine_apart_nonprincipal fine_apart_principal)
open GridCoverSchema (subst_characterTable)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The untwisted list of the model at one point -/

/-- **The entries of the nonprincipal part of the untwisted list are away from a point with
`|x| ≤ anchor J − 7/16` where the product has the margin `a/D`.** -/
theorem untwisted_list_apart (q J k kp x a D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le (two*(D * pw (charCap q J) (count q))) (unit (succ k))) :
    Γ ⊢[PRAAx] factorsApart (untwistedRoots q J k) x one
      (num 32*(num 16*charCap q J)*(D * pw (charCap q J) (count q))) := by
  refine fold_apart rootsF (ordinals (count q)) (levelData q J k) (count q) x one _ ?_
  unfold blocksApart
  ipra_enter [ho] with [hq, hk, hx, hxb, ha, hD, low, room]
    using [subst_unit, subst_anchor, subst_charCap, GeneratedExponentTables.subst_count,
      subst_characterTable, subst_ordinals, subst_levelData]
  have h1 := fine_apart_nonprincipal (Syn.shift q) (Syn.shift J) (Syn.shift k) (Syn.shift kp)
    (Syn.shift x) (Syn.shift a) (Syn.shift D) (var 0) hq ho hk hx hxb ha hD low room
  exact apart_congr _ _ _
    (untwisted_block (Syn.shift q) (Syn.shift J) (Syn.shift k) (var 0) ho).eqSymm h1

/-- **The entries of the untwisted list of the model are away from a point with
`|x| ≤ anchor J − 7/16` where the product has the margin `a/D`**: distance at least
`1/(32·16·M·D·M^(count q))`. -/
theorem model_list_apart (q J k kp x a D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le (two*(D * pw (charCap q J) (count q))) (unit (succ k)))
    (roomp : Γ ⊢[PRAAx] le (two*(D * pw (charCap q J) (count q))) (unit (succ kp))) :
    Γ ⊢[PRAAx] factorsApart (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) x
      one (num 32*(num 16*charCap q J)*(D * pw (charCap q J) (count q))) :=
  apart_append _ _ _ _ _ (untwisted_list_apart q J k kp x a D hq hk hx hxb ha hD low room)
    (fine_apart_principal q J k kp x a D hq hsp hx hxb ha hD low roomp)

/-! ### The floor of the margins of the closed form -/

/-- **The margins of the closed form at all `j ≤ i ≤ Nm` are at least `a/(D·2·4^(U·(G+1)))`**,
for the mesh choice of `FinePositionVertical` and any mesh program `c`. -/
theorem fine_mesh_floor (c : PTm 2) (q J k kp a D Gn B Ek S : PTm 1) (Nm x i j t U : PTm n)
    (hj : Γ ⊢[PRAAx] le j i) (hi : Γ ⊢[PRAAx] le i Nm)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (below : Γ ⊢[PRAAx] allBelow
      (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
        (succ (count q))) c)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) i x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c j x))
      (inst1 a x) (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have e16 : inst1 (num 16 : PTm 1) x = num 16 := by simp [inst1]
  have e1 : inst1 (one : PTm 1) x = one := by simp [inst1]
  have hX : Γ ⊢[PRAAx] le one
      (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le (cap_positive _ _) _) hD) (by ipra_pos)
  have hUX := tall_factor_positive U _ hU hX
  have ht1 := choice_factor_positive _ t hUX (fine_factor _ t ht)
  have hS := choice_mesh_positive (inst1 Gn x) (inst1 S x) t eS ht1
  have m := margin_elim c q J k kp a D Gn S (num 16) one S (closeNum (num 16) q J B) Ek j x
    (all_below_at _ _ _ i x j below hj)
  rw [e16, e1] at m
  exact floor_lower _ _ _ _ _ _ _ _ _ j Nm t (two*(U*succ (inst1 Gn x))) (le_trans hj hi)
    (tall_steps (inst1 Gn x) (inst1 S x) t Nm U eS hNmS) hS hD
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hS hEk) hS)
    (choice_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) _ _ t eS ht1 hEk hEkN)
    (choice_half_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) _ _ t eS hEkN)
    (fine_tall_loss (inst1 Gn x) (inst1 S x) _ (inst1 D x) (inst1 a x) Nm t _ U eS ha hNmS ht) m

/-! ### The centres of a path -/

/-- The list `Ru(x)` is away from the point `c(j, x)`. -/
def apartAt (Ru : PTm 1) (c : PTm 2) (e F j x : PTm n) : Fm PTm n :=
  factorsApart (inst1 Ru x) (inst2 c j x) e F
ipra_subst apartAt

/-- The list `Ru(x)` is away from every point `c(j, x)`, `j ≤ T`. -/
def pathApart (Ru : PTm 1) (c : PTm 2) (e F T x : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift T) ⟶
    apartAt Ru c (Syn.shift e) (Syn.shift F) (var 0) (Syn.shift x))
ipra_subst pathApart [Syn.subst_shift, Syn.shift_subst]

theorem path_apart_at (Ru : PTm 1) (c : PTm 2) (e F T x j : PTm n)
    (h : Γ ⊢[PRAAx] pathApart Ru c e F T x) (hj : Γ ⊢[PRAAx] le j T) :
    Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (inst2 c j x) e F := by
  have r : Γ ⊢[PRAAx] apartAt Ru c e F j x := by
    ipra_elim h at j with [hj] using [pathApart]
  exact r

/-- `pathApart` is monotone in the distance. -/
theorem path_apart_mono (Ru : PTm 1) (c : PTm 2) (e F e' F' T x : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hF' : Γ ⊢[PRAAx] le one F')
    (h : Γ ⊢[PRAAx] le (e'*F) (e*F'))
    (far : Γ ⊢[PRAAx] pathApart Ru c e F T x) : Γ ⊢[PRAAx] pathApart Ru c e' F' T x := by
  unfold pathApart
  ipra_enter [hj] with [hF, hF', h]
  exact apart_mono _ _ _ _ _ _ hF hF' h (far.allOpen.wk.impE hj)

/-- `pathApart` restricts to a shorter path. -/
theorem path_apart_restrict (Ru : PTm 1) (c : PTm 2) (e F T T' x : PTm n)
    (hT : Γ ⊢[PRAAx] le T' T)
    (far : Γ ⊢[PRAAx] pathApart Ru c e F T x) : Γ ⊢[PRAAx] pathApart Ru c e F T' x := by
  unfold pathApart
  ipra_enter [hj] with [hT]
  exact far.allOpen.wk.impE (le_trans hj hT)

/-- `32·(16·M)·(D·2·4^(U·(G+1))·M^(count q))`: the denominator of the distance of the mesh
points from the entries of the untwisted list of the model. -/
def sepDen (q J D Gn U : PTm n) : PTm n :=
  num 32*(num 16*charCap q J)*((D*(two*pw two (two*(U*succ Gn)))) * pw (charCap q J) (count q))
ipra_subst sepDen [subst_charCap, GeneratedExponentTables.subst_count]

theorem sep_den_positive (q J D Gn U : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (sepDen q J D Gn U) := by
  unfold sepDen
  ipra_pos [cap_positive (Γ := Γ) q J]

/-- One point of a mesh in the disk `|c| ≤ anchor J − 7/16`: the untwisted list of the model is at
distance at least `1/F₀` from it. -/
theorem mesh_point_apart (c : PTm 2) (q J k kp a D Gn B Ek S : PTm 1) (Nm x i j t U : PTm n)
    (hj : Γ ⊢[PRAAx] le j i) (hi : Γ ⊢[PRAAx] le i Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hc : Γ ⊢[PRAAx] canonical (inst2 c j x))
    (hcb : Γ ⊢[PRAAx] bounded (inst2 c j x) (monus (num 16*anchor (inst1 J x)) (num 7))
      (num 16))
    (below : Γ ⊢[PRAAx] allBelow
      (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
        (succ (count q))) c)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) i x) :
    Γ ⊢[PRAAx] factorsApart
      (append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
      (inst2 c j x) one (sepDen (inst1 q x) (inst1 J x) (inst1 D x) (inst1 Gn x) U) := by
  have low := fine_mesh_floor c q J k kp a D Gn B Ek S Nm x i j t U hj hi hD hEk ha hU eS ht hNmS
    hEkN below
  have hroom : Γ ⊢[PRAAx] le
      (two*(inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))) (inst1 Ek x) := by
    ipra_le 2 * sl hBfloor + sl small
  unfold sepDen
  exact model_list_apart (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) (inst2 c j x) (inst1 a x)
    (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))) hq hk hsp hc hcb ha (by ipra_pos) low
    (le_trans hroom hEk1) (le_trans hroom hEk2)

/-- **The centres `j ≤ i` of the path along the mesh going up are at distance at least `1/F₀`
from every entry of the untwisted list of the model**, from the margins at all `j ≤ i`. -/
theorem vert_path_apart (Ru q J k kp a D Gn B Ek S a1 : PTm 1) (Nm x i t U d : PTm n)
    (hi : Γ ⊢[PRAAx] le i Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (below : Γ ⊢[PRAAx] allBelow
      (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
        (succ (count q))) (vertPoint J S a1))
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) i x) :
    Γ ⊢[PRAAx] pathApart Ru (vertPoint J S a1) one
      (sepDen (inst1 q x) (inst1 J x) (inst1 D x) (inst1 Gn x) U) i x := by
  unfold pathApart
  ipra_enter [hj] with [hi, hq, hk, hsp, hD, hEk, ha, hU, eS, ht, hNmS, hS, ed, hr, hUJ, hEk1,
    hEk2, hBfloor, small, hEkN, eRu, below]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count, PrincipalTaylorSplit.subst_roots,
      RealSegmentMargin.subst_untwistedRoots, subst_append]
  have pos := fine_vert_position J S a1 (Syn.shift Nm) (var 0) (Syn.shift x) (Syn.shift d)
    (Syn.shift U) hS ed hr hNmS hUJ (le_trans hj hi)
  have h1 := mesh_point_apart (vertPoint J S a1) q J k kp a D Gn B Ek S (Syn.shift Nm) (Syn.shift x)
    (Syn.shift i) (var 0) (Syn.shift t) (Syn.shift U) hj hi hq hk hsp hD hEk ha hU eS ht hNmS hEk1
    hEk2 hBfloor small hEkN pos.andE₁ pos.andE₂ below
  unfold apartAt
  exact apart_congr _ _ _ eRu.eqSymm h1

/-- **The same on the mesh going down.** -/
theorem mirror_path_apart (Ru q J k kp a D Gn B Ek S a1 : PTm 1) (Nm x i t U d : PTm n)
    (hi : Γ ⊢[PRAAx] le i Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x)) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D x*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)))
    (below : Γ ⊢[PRAAx] allBelow
      (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
        (succ (count q))) (mirrorPoint J S a1))
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) i x) :
    Γ ⊢[PRAAx] pathApart Ru (mirrorPoint J S a1) one
      (sepDen (inst1 q x) (inst1 J x) (inst1 D x) (inst1 Gn x) U) i x := by
  unfold pathApart
  ipra_enter [hj] with [hi, hq, hk, hsp, hD, hEk, ha, hU, eS, ht, hNmS, hS, ed, hr, hUJ, hEk1,
    hEk2, hBfloor, small, hEkN, eRu, below]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count, PrincipalTaylorSplit.subst_roots,
      RealSegmentMargin.subst_untwistedRoots, subst_append]
  have pos := fine_mirror_position J S a1 (Syn.shift Nm) (var 0) (Syn.shift x) (Syn.shift d)
    (Syn.shift U) hS ed hr hNmS hUJ (le_trans hj hi)
  have h1 := mesh_point_apart (mirrorPoint J S a1) q J k kp a D Gn B Ek S (Syn.shift Nm)
    (Syn.shift x) (Syn.shift i) (var 0) (Syn.shift t) (Syn.shift U) hj hi hq hk hsp hD hEk ha hU eS
    ht hNmS hEk1 hEk2 hBfloor small hEkN pos.andE₁ pos.andE₂ below
  unfold apartAt
  exact apart_congr _ _ _ eRu.eqSymm h1

#print axioms untwisted_list_apart
#print axioms model_list_apart
#print axioms fine_mesh_floor
#print axioms path_apart_at
#print axioms path_apart_mono
#print axioms path_apart_restrict
#print axioms mesh_point_apart
#print axioms vert_path_apart
#print axioms mirror_path_apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaApart
