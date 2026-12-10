import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMargin

/-!
# The margin of the product of all tables along a mesh in the fine position format

`RealSegmentMargin.character_margin_floor` with the position of the mesh points in the inner
disk of the principal table over an arbitrary denominator `Bp` (`FinePositionCaps`):

    `finePointSchema c h Rn Rp Bp Nm x`:  `|c(i, x)| ≤ Rn/128`, `|c(i, x)| ≤ Rp/Bp`,
    `fitn : Rn·Dc + 128 ≤ (128·anchor J − 2)·Dc`           (unchanged),
    `fitp : (Rp·Dc + Bp)·8 ≤ (8·anchor J − 3)·(Bp·Dc)`     (`Rp/Bp + 1/Dc ≤ anchor J − 3/8`),
    `hRp  : Rp ≤ Bp·anchor J`                              (was `Rp ≤ 8·anchor J`).

Everything else is as in `RealSegmentMargin`: the same programs of the datum, the same
`positivitySchema` (it does not mention the position), the same inequalities between the
constants, the same conclusion. The letter `B` keeps its meaning there (the reciprocal of the
margin of one factor); the denominator of the position is `Bp`.

## Results

* `fine_root_stage`: the two halves of `rootLogStage` at one mesh point;
* `fine_root_schema`: `rootLogSchema` from `positivitySchema`;
* `fine_margin_floor`: for every `j ≤ Nm`, `|P(c(j, x))| ≥ a/(D·2·2^jj)`.

## Reuse

Used unchanged: `RealSegmentMargin.positivitySchema`, `positivity_at`, `margin_elim`,
`closeNum`; `RealSegmentPower.floor_lower`; `RealSegmentClose.character_close_schema` (it takes
the caps as `capBlocks` and the position only as `|x| ≤ anchor J`);
`RealSegmentRoots.character_root_sum_model`. Restated: `root_stage`, `root_schema`,
`character_margin_floor`, whose hypothesis is `pointSchema`.

Not proved here (explicit hypotheses of `fine_margin_floor`): those of
`character_margin_floor` in the form above, and `1 ≤ Bp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionMargin

open_ipra
open LeanProofs.IPRA.Analysis
open RationalValueBounds (upper_congr)
open GaussianCoefficientNameBounds (unit subst_unit bounded_radius_mono)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open FarRightSums (ordinals)
open MarginStepInduction (allBelow all_below_at)
open MarginStepPropagation (tableValue)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (familyTable rootLogStage rootLogSchema transferNum transferDen)
open MarginFamilyCharacters (charTableF charRootsF charData charCap subst_charCap)
open MarginFamilyCharacterMargin (characterTable outer_at data_at size_at)
open RealSegmentRoots (character_root_sum_model)
open RealSegmentPower (floor_lower)
open RealSegmentClose (character_close_schema)
open RealSegmentMargin (closeNum close_num_at positivityStage positivitySchema positivity_at
  margin_elim)
open FinePositionCaps (fine_caps finePointSchema fine_point_at fine_margin_propagation_roots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### One mesh point -/

/-- **The two halves of `rootLogStage` at one mesh point**, with the mesh in the fine format. -/
theorem fine_root_stage (c : PTm 2) (q J k kp a D Gn Gd Dc A E B Ek : PTm 1)
    {h Rn Rp Bp Nm x i t jj : PTm n}
    (hi : Γ ⊢[PRAAx] lt i Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hBp : Γ ⊢[PRAAx] le one Bp)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le ((Rp*inst1 Dc x+Bp)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*(Bp*inst1 Dc x)))
    (hRp : Γ ⊢[PRAAx] le Rp (Bp*anchor (inst1 J x)))
    (points : Γ ⊢[PRAAx] finePointSchema c h Rn Rp Bp Nm x)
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
  have p := fine_point_at c h Rn Rp Bp Nm x i points hi
  have caps := fine_caps (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) (inst2 c i x) Rn Rp Bp
    (inst1 Dc x) hq hBp hDc p.andE₂.andE₂.andE₁ fitn p.andE₂.andE₂.andE₂ fitp
  have hxρ : Γ ⊢[PRAAx] bounded (inst2 c i x) (anchor (inst1 J x)) one :=
    bounded_radius_mono _ Rp Bp (anchor (inst1 J x)) one hBp
      (le_refl one) (by ipra_le sl hRp) p.andE₂.andE₂.andE₂
  have low := floor_lower _ _ _ _ _ _ _ _ _ i Nm t jj (le_of_lt hi) hNm hE hD
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hEk) hGd) hrate hG loss
    (margin_elim c q J k kp a D Gn Gd Dc A E (closeNum Dc q J B) Ek i x
      (all_below_at _ _ _ i x i below (le_refl i)))
  unfold rootLogStage; rw [outer_at, data_at, size_at]
  exact .andI
    (by rw [close_num_at]
        exact character_close_schema (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) (inst2 c i x)
          (inst1 Dc x) (inst1 a x) (inst1 D x*(two*pw two jj)) (inst1 B x) (inst1 Ek x) hq hk hsp
          p.andE₂.andE₁ hxρ hDc (by ipra_pos) hB hEk hEk1 hEk2 caps low
          (by ipra_le sl hBfloor + sl ha * 𝔞 (inst1 B x)) small)
    (upper_congr (congrFst (qmul_congr (.eqRefl h)
        (character_root_sum_model (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) (inst2 c i x)).eqSymm))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) up)

/-! ### The schema of the root form -/

/-- **`rootLogSchema` from `positivitySchema`**, with the mesh in the fine format. -/
theorem fine_root_schema (c : PTm 2) (q J k kp a D Gn Gd Dc A E B Ek : PTm 1)
    {h Rn Rp Bp Nm x t jj : PTm n}
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hBp : Γ ⊢[PRAAx] le one Bp)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le ((Rp*inst1 Dc x+Bp)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*(Bp*inst1 Dc x)))
    (hRp : Γ ⊢[PRAAx] le Rp (Bp*anchor (inst1 J x)))
    (points : Γ ⊢[PRAAx] finePointSchema c h Rn Rp Bp Nm x)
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
  ipra_enter [hlt, below] with [hq, hk, hsp, hBp, hDc, hE, hD, hGd, hEk, hB, ha, fitn, fitp,
    hRp, points, hEk1, hEk2, hBfloor, small, hNm, hrate, hG, loss, pos]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count]
  exact fine_root_stage c q J k kp a D Gn Gd Dc A E B Ek hlt hq hk hsp hBp hDc hE hD hGd hEk hB
    ha fitn fitp hRp points hEk1 hEk2 hBfloor small hNm hrate hG loss below
    (positivity_at c _ _ q J k kp pos hlt below)

/-! ### The margin along the mesh -/

/-- **The margin of the product of all tables does not decay along a mesh in the fine format**:
`|P(c(j, x))| ≥ a/(D·2·2^jj)` for every `j ≤ Nm`. The statement of
`RealSegmentMargin.character_margin_floor` with `finePointSchema c h Rn Rp Bp Nm x`,
`(Rp·Dc + Bp)·8 ≤ innerNumerator J·(Bp·Dc)` and `Rp ≤ Bp·anchor J` in place of
`pointSchema c h Rn Rp Nm x`, `Rp·Dc + 8 ≤ innerNumerator J·Dc` and `Rp ≤ 8·anchor J`. -/
theorem fine_margin_floor (c : PTm 2) (q J k kp a D Gn Gd Dc A E B Ek : PTm 1)
    (h Rn Rp Bp Nm x j t jj : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hBp : Γ ⊢[PRAAx] le one Bp)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le ((Rp*inst1 Dc x+Bp)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*(Bp*inst1 Dc x)))
    (hRp : Γ ⊢[PRAAx] le Rp (Bp*anchor (inst1 J x)))
    (points : Γ ⊢[PRAAx] finePointSchema c h Rn Rp Bp Nm x)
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
  floor_lower _ _ _ _ _ _ _ _ _ j Nm t jj hj hNm hE hD (by ipra_pos) hrate hG loss
    (fine_margin_propagation_roots c q J k kp a D Gn Gd Dc A E (closeNum Dc q J B) Ek h Rn Rp Bp
      Nm x j hj hq hBp hDc hE hA hh hhalf hD hGd hEk (le_of_lt hrate) fitn fitp points start
      (fine_root_schema c q J k kp a D Gn Gd Dc A E B Ek hq hk hsp hBp hDc hE hD hGd hEk hB ha
        fitn fitp hRp points hEk1 hEk2 hBfloor small hNm hrate hG loss pos))

#print axioms fine_root_stage
#print axioms fine_root_schema
#print axioms fine_margin_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionMargin
