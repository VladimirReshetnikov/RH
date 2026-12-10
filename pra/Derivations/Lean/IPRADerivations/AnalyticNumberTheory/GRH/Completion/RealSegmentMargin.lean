import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentClose

/-!
# A margin of the product of all tables along a mesh, from one one-sided bound of the root sum

Setting of `MarginFamilyCharacterMargin`: the product table `P = characterTable q J k kp` of the
`count q + 1` scheduled tables of the characters modulo `q`, mesh points `c(i, x)`,
`c(i+1, x) = c(i, x) − h`, canonical and in the two inner disks (`pointSchema`), the common cap
`M = charCap q J` on `|w| ≤ 1/Dc`, the step `|h| ≤ A/E`. All constants are programs of one datum
`x`.

The root form of the propagation (`character_margin_propagation_roots`) asks at each mesh point
for two things under the margins at all earlier points (`rootLogSchema`): (1) every table is
within `Ee/Ek` of the root sum of its split, and (2) `Re (h·Σ_r 1/(c(i) − r)) ≤ Gn/Gd` over the
concatenated root list. Here (1) is DERIVED from the margins, so that (2) is the only schema
left:

* `positivitySchema`: for every `i < Nm`, IF the margins of `P` hold at all `j ≤ i` THEN

      `Re (h·rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) (c(i, x)))
          ≤ Gn/Gd`

  (the same antecedent `allBelow` and the same `upper` format as `rootLogSchema`; the list is the
  untwisted list of the model, equal to the family's list by
  `RealSegmentRoots.character_roots_append`);
* `character_margin_floor`: from the start `|P(c(0, x))| ≥ a/D`, `positivitySchema` and the
  inequalities between the constants listed below, for every `j ≤ Nm`:

      `|P(c(j, x))| ≥ a/(D·2·2^jj)`.

  The margin does not decay along the mesh.

The constants: `B` with `D·2·2^jj·M^(count q) ≤ B` (the reciprocal of the margin of one factor),
`Ee = closeNum = 2B + Dc·M·2B²`, the common precision `Ek` of the splits (`2B ≤ Ek`,
`Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`), the transferred one-sided bound
`Gn′/Gd′ = (A·(count q + 1)·Ee·Gd + Gn·E·Ek)/(E·Ek·Gd)`, and two terms `t`, `jj` with

    `Nm ≤ t·jj`,   `Gn′ < Gd′`,   `2·t·Gn′ ≤ Gd′`,
    `Nm·8·Dc²·M^(count q + 1)·A²·D·2·2^jj ≤ a·E²`

(`RealSegmentPower.closed_margin_floor`: the bound per step is at most `1/(2t)`, the number of
steps at most `t·jj`, and the second-order losses are at most half of the first-order margin).

Why (1) follows: at the mesh point `i` the antecedent of the schema gives the closed-form margin
at `i`, which is at least `a/(D·2·2^jj)` by the inequalities; `RealSegmentClose` turns the margin
of the product into the distance of every table from the root sum of its split. The nonprincipal
splits succeed for `550 ≤ k`; the success tag of the principal split is a hypothesis.

Not proved here (explicit hypotheses of `character_margin_floor`): `q = succ (pred q)`,
`550 ≤ k`, `status q J kp = 1`, positivity of the constants, `|h| ≤ A/E`, `2·Dc·A ≤ E`, the two
radius inequalities, `Rp ≤ 8·anchor J`, `pointSchema`, the start margin, the inequalities
between the constants listed above, and `positivitySchema`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append fold subst_fold)
open RationalValueBounds (upper upper_congr)
open GaussianCoefficientNameBounds (unit subst_unit bounded_radius_mono)
open GaussianRationalHorner (canonical evaluate qzero qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open FarRightSums (ordinals levelData subst_levelData untwistedRoots)
open MarginStepInduction (marginAt allBelow all_below_at)
open MarginStepPropagation (tableValue table_value_at)
open MarginStepClosedForm (marginNum marginDen closedNum closedDen closed_num_at closed_den_at)
open MarginFamilyStep (closeBlocks)
open MarginFamilyPropagation (familyTable family_table_at cap_program_at rootLogStage rootLogSchema
  transferNum transferDen transfer_num_at transfer_den_at)
open MarginFamilyCharacters (charTableF charRootsF charData subst_charData subst_ordinals charCap
  subst_charCap character_caps)
open MarginFamilyCharacterMargin (characterTable characterRoots outer_at data_at size_at
  cap_program pointStage pointSchema point_at character_margin_propagation_roots)
open RealSegmentRoots (character_root_sum_model)
open RealSegmentPower (floor_lower)
open RealSegmentClose (character_close_schema)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

ipra_subst untwistedRoots [subst_fold, subst_levelData, subst_ordinals]

/-! ### The numerator of the closeness of a table to its root sum -/

/-- `2B + Dc·M·2B²`, `M = charCap q J`: the numerator of the distance of the logarithmic
derivative of a table with the margin `1/B` from the root sum of its split
(`MarginFamilyClose`), as a program of the datum. -/
def closeNum (Dc q J B : PTm 1) : PTm 1 := two*B+(Dc*charCap q J)*(two*B*B)

theorem close_num_at (Dc q J B : PTm 1) (x : PTm n) :
    inst1 (closeNum Dc q J B) x =
      two*inst1 B x+(inst1 Dc x*charCap (inst1 q x) (inst1 J x))*(two*inst1 B x*inst1 B x) := by
  simp [closeNum, inst1]

/-! ### The one remaining schema -/

/-- `Re (h·rootSum (untwistedRoots ++ principal roots) (c(i, x))) ≤ Gn/Gd`. -/
def positivityStage (c : PTm 2) (q J k kp h Gn Gd i x : PTm n) : Fm PTm n :=
  upper (fstT (qmul h
    (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
      (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
      (inst2 c i x)))) (fstT (qzero : PTm n)) Gn Gd
ipra_subst positivityStage [subst_untwistedRoots, subst_append, PrincipalTaylorSplit.subst_roots]

/-- **The positivity input.** For every `i < Nm`: the margins of the product table at all `j ≤ i`
give the one-sided bound of the root sum of the untwisted list of the model at the `i`-th mesh
point. -/
def positivitySchema (c μ δ : PTm 2) (q J k kp : PTm 1) (h Gn Gd Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q))) c) μ δ (var 0) (Syn.shift x) ⟶
    positivityStage c (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x)) (inst1 k (Syn.shift x))
      (inst1 kp (Syn.shift x)) (Syn.shift h) (Syn.shift Gn) (Syn.shift Gd) (var 0) (Syn.shift x))
ipra_subst positivitySchema [Syn.subst_shift, Syn.shift_subst]

theorem positivity_at (c μ δ : PTm 2) (q J k kp : PTm 1) {h Gn Gd Nm x i : PTm n}
    (H : Γ ⊢[PRAAx] positivitySchema c μ δ q J k kp h Gn Gd Nm x) (hi : Γ ⊢[PRAAx] lt i Nm)
    (below : Γ ⊢[PRAAx] allBelow (tableValue (familyTable charTableF (ordinals (succ (count q)))
      (charData q J k kp) (succ (count q))) c) μ δ i x) :
    Γ ⊢[PRAAx] positivityStage c (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) h Gn Gd i x := by
  ipra_elim H at i with [hi, below] using [positivitySchema]

/-! ### The margin at one index, read off the programs -/

/-- The margin of the closed form at the index `i`, with the programs evaluated. -/
theorem margin_elim (c : PTm 2) (q J k kp a D Gn Gd Dc A E Ee Ek : PTm 1) (i x : PTm n)
    (hm : Γ ⊢[PRAAx] marginAt
      (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
        (succ (count q))) c)
      (closedNum a D (transferNum (succ (count q)) A E Ee Ek Gn Gd) (transferDen E Ek Gd) Dc A E
        (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen E Ek Gd) E) i x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c i x))
      (marginNum (inst1 a x) (inst1 D x)
        (inst1 A x*(succ (count (inst1 q x))*inst1 Ee x)*inst1 Gd x+
          inst1 Gn x*(inst1 E x*inst1 Ek x))
        (inst1 E x*inst1 Ek x*inst1 Gd x) (inst1 Dc x) (inst1 A x) (inst1 E x)
        (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))) i)
      (marginDen (inst1 D x) (inst1 E x*inst1 Ek x*inst1 Gd x) (inst1 E x) i) := by
  unfold marginAt at hm
  rw [table_value_at, family_table_at, closed_num_at, closed_den_at, cap_program_at,
    transfer_num_at, transfer_den_at, outer_at, data_at, size_at, cap_program] at hm
  exact hm

/-! ### One mesh point -/

/-- **The two halves of `rootLogStage` at one mesh point**: the closeness of every table to the
root sum of its split from the margins at the earlier points, and the one-sided bound transported
from the untwisted list of the model. -/
theorem root_stage (c : PTm 2) (q J k kp a D Gn Gd Dc A E B Ek : PTm 1)
    {h Rn Rp Nm x i t jj : PTm n}
    (hi : Γ ⊢[PRAAx] lt i Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le (Rp*inst1 Dc x+num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*inst1 Dc x))
    (hRp : Γ ⊢[PRAAx] le Rp (num 8*anchor (inst1 J x)))
    (points : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two jj)*pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hNm : Γ ⊢[PRAAx] le Nm (t*jj))
    (hrate : Γ ⊢[PRAAx] lt
      (inst1 A x*(succ (count (inst1 q x))*inst1 (closeNum Dc q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 E x*inst1 Ek x))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le
      (two*(t*(inst1 A x*(succ (count (inst1 q x))*inst1 (closeNum Dc q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 E x*inst1 Ek x))))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (loss : Γ ⊢[PRAAx] le
      (Nm*(num 8*(inst1 Dc x*inst1 Dc x*
        pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x))))*
        (inst1 A x*inst1 A x))*inst1 D x*(two*pw two jj))
      (inst1 a x*(inst1 E x*inst1 E x)))
    (below : Γ ⊢[PRAAx] allBelow
      (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
        (succ (count q))) c)
      (closedNum a D (transferNum (succ (count q)) A E (closeNum Dc q J B) Ek Gn Gd)
        (transferDen E Ek Gd) Dc A E (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen E Ek Gd) E) i x)
    (up : Γ ⊢[PRAAx] positivityStage c (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) h
      (inst1 Gn x) (inst1 Gd x) i x) :
    Γ ⊢[PRAAx] rootLogStage charTableF charRootsF c (inst1 (ordinals (succ (count q))) x)
      (inst1 (charData q J k kp) x) (inst1 (succ (count q)) x) h (inst1 (closeNum Dc q J B) x)
      (inst1 Ek x) (inst1 Gn x) (inst1 Gd x) i x := by
  have p := point_at c h Rn Rp Nm x i points hi
  have hx : Γ ⊢[PRAAx] canonical (inst2 c i x) := p.andE₂.andE₁
  have hxn : Γ ⊢[PRAAx] bounded (inst2 c i x) Rn (num 128) := p.andE₂.andE₂.andE₁
  have hxp : Γ ⊢[PRAAx] bounded (inst2 c i x) Rp (num 8) := p.andE₂.andE₂.andE₂
  have caps := character_caps (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) (inst2 c i x) Rn Rp
    (inst1 Dc x) hq hDc hxn fitn hxp fitp
  have hxρ : Γ ⊢[PRAAx] bounded (inst2 c i x) (anchor (inst1 J x)) one :=
    bounded_radius_mono _ Rp (num 8) (anchor (inst1 J x)) one (Common.one_le_succ (num 7))
      (le_refl one) (le_congr (Common.mul_one_right Rp).eqSymm (mul_comm _ _) hRp) hxp
  have hGd' : Γ ⊢[PRAAx] le one (inst1 E x*inst1 Ek x*inst1 Gd x) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hEk) hGd
  have low := floor_lower _ _ _ _ _ _ _ _ _ i Nm t jj (le_of_lt hi) hNm hE hD hGd' hrate hG loss
    (margin_elim c q J k kp a D Gn Gd Dc A E (closeNum Dc q J B) Ek i x
      (all_below_at _ _ _ i x i below (le_refl i)))
  have hDcut : Γ ⊢[PRAAx] le one (inst1 D x*(two*pw two jj)) :=
    Common.one_le_mul _ _ hD
      (Common.one_le_mul _ _ Common.one_le_two (pw_one_le Common.one_le_two jj))
  have floor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two jj)*pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 a x*inst1 B x) := by
    ipra_le sl hBfloor + sl ha * 𝔞 (inst1 B x)
  have close : Γ ⊢[PRAAx] closeBlocks charTableF charRootsF (inst1 (ordinals (succ (count q))) x)
      (inst1 (charData q J k kp) x) (inst1 (succ (count q)) x) (inst2 c i x)
      (inst1 (closeNum Dc q J B) x) (inst1 Ek x) := by
    rw [outer_at, data_at, size_at, close_num_at]
    exact character_close_schema (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) (inst2 c i x)
      (inst1 Dc x) (inst1 a x) (inst1 D x*(two*pw two jj)) (inst1 B x) (inst1 Ek x) hq hk hsp hx
      hxρ hDc hDcut hB hEk hEk1 hEk2 caps low floor small
  have sum : Γ ⊢[PRAAx] upper
      (fstT (qmul h (rootSum
        (fold charRootsF (inst1 (ordinals (succ (count q))) x) (inst1 (charData q J k kp) x)
          (inst1 (succ (count q)) x))
        (length (fold charRootsF (inst1 (ordinals (succ (count q))) x)
          (inst1 (charData q J k kp) x) (inst1 (succ (count q)) x)))
        (inst2 c i x)))) (fstT (qzero : PTm n)) (inst1 Gn x) (inst1 Gd x) := by
    rw [outer_at, data_at, size_at]
    exact upper_congr
      (congrFst (qmul_congr (.eqRefl h)
        (character_root_sum_model (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)
          (inst2 c i x)).eqSymm))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) up
  unfold rootLogStage
  exact .andI close sum

/-! ### The schema of the root form -/

/-- **`rootLogSchema` from `positivitySchema`.** -/
theorem root_schema (c : PTm 2) (q J k kp a D Gn Gd Dc A E B Ek : PTm 1)
    {h Rn Rp Nm x t jj : PTm n}
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le (Rp*inst1 Dc x+num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*inst1 Dc x))
    (hRp : Γ ⊢[PRAAx] le Rp (num 8*anchor (inst1 J x)))
    (points : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two jj)*pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hNm : Γ ⊢[PRAAx] le Nm (t*jj))
    (hrate : Γ ⊢[PRAAx] lt
      (inst1 A x*(succ (count (inst1 q x))*inst1 (closeNum Dc q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 E x*inst1 Ek x))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le
      (two*(t*(inst1 A x*(succ (count (inst1 q x))*inst1 (closeNum Dc q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 E x*inst1 Ek x))))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (loss : Γ ⊢[PRAAx] le
      (Nm*(num 8*(inst1 Dc x*inst1 Dc x*
        pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x))))*
        (inst1 A x*inst1 A x))*inst1 D x*(two*pw two jj))
      (inst1 a x*(inst1 E x*inst1 E x)))
    (pos : Γ ⊢[PRAAx] positivitySchema c
      (closedNum a D (transferNum (succ (count q)) A E (closeNum Dc q J B) Ek Gn Gd)
        (transferDen E Ek Gd) Dc A E (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen E Ek Gd) E) q J k kp h (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] rootLogSchema charTableF charRootsF c
      (closedNum a D (transferNum (succ (count q)) A E (closeNum Dc q J B) Ek Gn Gd)
        (transferDen E Ek Gd) Dc A E (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen E Ek Gd) E) (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) h (inst1 (closeNum Dc q J B) x) (inst1 Ek x) (inst1 Gn x) (inst1 Gd x)
      Nm x := by
  unfold rootLogSchema
  ipra_enter [hlt, below] with [hq, hk, hsp, hDc, hE, hD, hGd, hEk, hB, ha, fitn, fitp, hRp,
    points, hEk1, hEk2, hBfloor, small, hNm, hrate, hG, loss, pos]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count]
  exact root_stage c q J k kp a D Gn Gd Dc A E B Ek hlt hq hk hsp hDc hE hD hGd hEk hB ha fitn
    fitp hRp points hEk1 hEk2 hBfloor small hNm hrate hG loss below
    (positivity_at c _ _ q J k kp pos hlt below)

/-! ### The margin along the mesh -/

/-- **The margin of the product of all tables does not decay along the mesh**:
`|P(c(j, x))| ≥ a/(D·2·2^jj)` for every `j ≤ Nm`, from the start margin and the one-sided bound of
the root sum of the untwisted list of the model. -/
theorem character_margin_floor (c : PTm 2) (q J k kp a D Gn Gd Dc A E B Ek : PTm 1)
    (h Rn Rp Nm x j t jj : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le (Rp*inst1 Dc x+num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*inst1 Dc x))
    (hRp : Γ ⊢[PRAAx] le Rp (num 8*anchor (inst1 J x)))
    (points : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c zero x))
      (inst1 a x) (inst1 D x))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D x*(two*pw two jj)*pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hNm : Γ ⊢[PRAAx] le Nm (t*jj))
    (hrate : Γ ⊢[PRAAx] lt
      (inst1 A x*(succ (count (inst1 q x))*inst1 (closeNum Dc q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 E x*inst1 Ek x))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le
      (two*(t*(inst1 A x*(succ (count (inst1 q x))*inst1 (closeNum Dc q J B) x)*inst1 Gd x+
        inst1 Gn x*(inst1 E x*inst1 Ek x))))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (loss : Γ ⊢[PRAAx] le
      (Nm*(num 8*(inst1 Dc x*inst1 Dc x*
        pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x))))*
        (inst1 A x*inst1 A x))*inst1 D x*(two*pw two jj))
      (inst1 a x*(inst1 E x*inst1 E x)))
    (pos : Γ ⊢[PRAAx] positivitySchema c
      (closedNum a D (transferNum (succ (count q)) A E (closeNum Dc q J B) Ek Gn Gd)
        (transferDen E Ek Gd) Dc A E (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen E Ek Gd) E) q J k kp h (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c j x))
      (inst1 a x) (inst1 D x*(two*pw two jj)) :=
  floor_lower _ _ _ _ _ _ _ _ _ j Nm t jj hj hNm hE hD
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hEk) hGd) hrate hG loss
    (character_margin_propagation_roots c q J k kp a D Gn Gd Dc A E (closeNum Dc q J B) Ek h Rn Rp
      Nm x j hj hq hDc hE hA hh hhalf hD hGd hEk (le_of_lt hrate) fitn fitp points start
      (root_schema c q J k kp a D Gn Gd Dc A E B Ek hq hk hsp hDc hE hD hGd hEk hB ha fitn fitp
        hRp points hEk1 hEk2 hBfloor small hNm hrate hG loss pos))

#print axioms root_stage
#print axioms root_schema
#print axioms character_margin_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentMargin
