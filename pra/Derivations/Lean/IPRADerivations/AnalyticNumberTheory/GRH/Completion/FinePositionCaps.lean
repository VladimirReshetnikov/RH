import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin

/-!
# Mesh points with the principal position over an arbitrary denominator: caps and propagation

`MarginFamilyCharacterMargin.pointSchema` states the position of a mesh point in the inner disk
of the principal table as `|c| ≤ Rp/8` with a natural number `Rp` of eighths, and the radius
inequality `Rp·Dc + 8 ≤ (8·anchor J − 3)·Dc`. For every `Dc ≥ 8` this is `Rp ≤ 8·anchor J − 4`:
the admissible position is `|c| ≤ anchor J − 1/2` whatever the radius `1/Dc` of the caps is
(row of `VerticalSegmentCut`, "Geometric finding"). The inner disk of the principal table has
the radius `innerNumerator J/8 = anchor J − 3/8`, so `|c| ≤ anchor J − 3/8 − 1/Dc` has room; only
the denominator `8` of the position does not express it.

Here the position of the principal table is stated over an arbitrary denominator `Bp`:

    `|c| ≤ Rp/Bp`,     `(Rp·Dc + Bp)·8 ≤ (8·anchor J − 3)·(Bp·Dc)`
        (`⟺ Rp/Bp + 1/Dc ≤ (8·anchor J − 3)/8`, exactly: no intermediate rounding).

The nonprincipal position is kept as it is (`|c| ≤ Rn/128`,
`Rn·Dc + 128 ≤ (128·anchor J − 2)·Dc`, i.e. `|c| ≤ anchor J − 1/64 − 1/Dc`): it does not bind,
because the principal inner radius `anchor J − 3/8` is the smaller one.

## Results

* `fine_caps`: `MarginFamilyCap.capBlocks` for the `count q + 1` scheduled tables on `|w| ≤ 1/Dc`
  about `x`, from the two positions and the two radius inequalities above
  (`FloorFromMarginCaps.character_caps_wide` with the position rewritten over `Bp·Dc`);
* `finePointStage c h Rn Rp Bp i x`, `finePointSchema c h Rn Rp Bp Nm x`: the analogues of
  `pointStage`, `pointSchema` with `bounded (c(i, x)) Rp Bp` in place of
  `bounded (c(i, x)) Rp (num 8)`; `fine_point_at`;
* `fine_of_point_schema`: `pointSchema c h Rn Rp Nm x` gives `finePointSchema c h Rn Rp (num 8) Nm x`
  (the old format is the case `Bp = 8`), and `fit_of_eighths`: the old radius inequality gives
  the new one at `Bp = 8`;
* `fine_character_mesh`: `MarginFamilyPropagation.familyMeshSchema` for the family of the
  character tables from `finePointSchema`;
* `fine_margin_propagation`, `fine_margin_propagation_roots`: the conclusions of
  `MarginFamilyCharacterMargin.character_margin_propagation` and
  `character_margin_propagation_roots`, verbatim, from `finePointSchema`.

## Reuse

`MarginFamilyPropagation.family_margin_propagation` and `family_margin_propagation_roots` (and
everything below them: `MarginFamilyStep`, `MarginFamilyLog`, `MarginFamilyFactor`,
`MarginFamilyCap`) take the caps as `familyMeshSchema`/`capBlocks` and are used unchanged.
Restated here are only the two wrappers of `MarginFamilyCharacterMargin` whose hypothesis is
`pointSchema`, and `character_mesh`.

Not proved here (explicit hypotheses): those of the two wrappers, with `1 ≤ Bp` added and the
principal radius inequality in the form displayed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionCaps

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open FarRightSums (ordinals)
open MarginStepClosedForm (marginNum marginDen closedNum closedDen)
open MarginFamilyCap (capBlocks)
open MarginFamilyPropagation (familyMeshSchema familyLogSchema
  rootLogSchema transferNum transferDen family_margin_propagation
  family_margin_propagation_roots)
open MarginFamilyCharacters (charTableF charRootsF charData charCap character_nonempty
  character_degree)
open MarginFamilyCharacterMargin (characterTable outer_at data_at size_at cap_program
  cap_positive pointStage pointSchema point_at)
open FloorFromMarginCaps (character_caps_wide)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The caps -/

/-- **The caps of the tables of all characters**, with the position of the point in the inner
disk of the principal table over an arbitrary denominator `Bp` and the exact radius inequality
`Rp/Bp + 1/Dc ≤ innerNumerator J/8`. -/
theorem fine_caps (q J k kp x Rn Rp Bp Dc : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hBp : Γ ⊢[PRAAx] le one Bp)
    (hDc : Γ ⊢[PRAAx] le one Dc)
    (hxn : Γ ⊢[PRAAx] bounded x Rn (num 128))
    (fitn : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc))
    (hxp : Γ ⊢[PRAAx] bounded x Rp Bp)
    (fitp : Γ ⊢[PRAAx] le ((Rp*Dc+Bp)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator J*(Bp*Dc))) :
    Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J) :=
  have hBD : Γ ⊢[PRAAx] le one (Bp*Dc) := Common.one_le_mul _ _ hBp hDc
  character_caps_wide q J k kp x Rn (Rp*Dc) (Bp*Dc) Dc (Rp*Dc+Bp) hq hBD hDc hxn fitn
    (bounded_radius_mono x Rp Bp (Rp*Dc) (Bp*Dc) hBp hBD
      (le_of_eq_add (d := zero) (by ipra_ring)) hxp)
    (le_of_eq_add (d := zero) (by ipra_ring)) fitp

/-- The radius inequality of the format in eighths gives the one of the fine format at
`Bp = 8`. -/
theorem fit_of_eighths (J Rp Dc : PTm n)
    (fitp : Γ ⊢[PRAAx] le (Rp*Dc+num 8) (PrincipalRightUniformDerivative.innerNumerator J*Dc)) :
    Γ ⊢[PRAAx] le ((Rp*Dc+num 8)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator J*(num 8*Dc)) := by
  ipra_le 8 * sl fitp

/-! ### The mesh -/

/-- The step equation and the position of the `i`-th mesh point: canonical, in the inner disk of
the nonprincipal tables (radius `Rn/128`) and of the principal table (radius `Rp/Bp`). -/
def finePointStage (c : PTm 2) (h Rn Rp Bp i x : PTm n) : Fm PTm n :=
  (qsub (inst2 c i x) h ≐ inst2 c (succ i) x) ⋏
  (canonical (inst2 c i x) ⋏
    (bounded (inst2 c i x) Rn (num 128) ⋏ bounded (inst2 c i x) Rp Bp))
ipra_subst finePointStage

/-- `finePointStage` at every `i < Nm`. -/
def finePointSchema (c : PTm 2) (h Rn Rp Bp Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    finePointStage c (Syn.shift h) (Syn.shift Rn) (Syn.shift Rp) (Syn.shift Bp) (var 0)
      (Syn.shift x))
ipra_subst finePointSchema [Syn.subst_shift, Syn.shift_subst]

theorem fine_point_at (c : PTm 2) (h Rn Rp Bp Nm x i : PTm n)
    (H : Γ ⊢[PRAAx] finePointSchema c h Rn Rp Bp Nm x) (hi : Γ ⊢[PRAAx] lt i Nm) :
    Γ ⊢[PRAAx] finePointStage c h Rn Rp Bp i x := by
  ipra_elim H at i with [hi] using [finePointSchema]

/-- **The format in eighths is the case `Bp = 8`.** -/
theorem fine_of_point_schema (c : PTm 2) (h Rn Rp Nm x : PTm n)
    (points : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x) :
    Γ ⊢[PRAAx] finePointSchema c h Rn Rp (num 8) Nm x := by
  unfold finePointSchema; ipra_enter [hlt] with [points]
  have p := point_at c _ _ _ _ _ (var 0) points hlt
  unfold pointStage at p
  unfold finePointStage
  exact p

/-- **The mesh hypotheses of the propagation**, from the positions of the mesh points in the
fine format and the stage-independent caps. -/
theorem fine_character_mesh (c : PTm 2) (q J k kp h Rn Rp Bp Dc Nm x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hBp : Γ ⊢[PRAAx] le one Bp)
    (hDc : Γ ⊢[PRAAx] le one Dc)
    (fitn : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc))
    (fitp : Γ ⊢[PRAAx] le ((Rp*Dc+Bp)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator J*(Bp*Dc)))
    (points : Γ ⊢[PRAAx] finePointSchema c h Rn Rp Bp Nm x) :
    Γ ⊢[PRAAx] familyMeshSchema charTableF c (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) h Dc (charCap q J) Nm x := by
  unfold familyMeshSchema; ipra_enter [hlt] with [hq, hBp, hDc, fitn, fitp, points]
  have p := fine_point_at c _ _ _ _ _ _ (var 0) points hlt
  exact .andI p.andE₁ (.andI p.andE₂.andE₁
    (fine_caps _ _ _ _ _ _ _ _ _ hq hBp hDc p.andE₂.andE₂.andE₁ fitn p.andE₂.andE₂.andE₂ fitp))

/-! ### The propagation -/

/-- **Margin propagation for the product of the tables of all characters**, from the one-sided
bound of the sum of the logarithmic derivatives, with the mesh in the fine format. -/
theorem fine_margin_propagation (c : PTm 2) (q J k kp a D Gn Gd Dc A E : PTm 1)
    (h Rn Rp Bp Nm x j : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hBp : Γ ⊢[PRAAx] le one Bp)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le (inst1 Gn x) (inst1 Gd x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le ((Rp*inst1 Dc x+Bp)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*(Bp*inst1 Dc x)))
    (points : Γ ⊢[PRAAx] finePointSchema c h Rn Rp Bp Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c zero x))
      (inst1 a x) (inst1 D x))
    (logs : Γ ⊢[PRAAx] familyLogSchema charTableF c
      (closedNum a D Gn Gd Dc A E (pw (charCap q J) (succ (count q)))) (closedDen D Gd E)
      (ordinals (succ (count q))) (charData q J k kp) (succ (count q)) h (inst1 Gn x)
      (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c j x))
      (marginNum (inst1 a x) (inst1 D x) (inst1 Gn x) (inst1 Gd x) (inst1 Dc x) (inst1 A x)
        (inst1 E x) (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))) j)
      (marginDen (inst1 D x) (inst1 Gd x) (inst1 E x) j) := by
  simpa only [characterTable, outer_at, data_at, size_at, cap_program] using
    family_margin_propagation charTableF c (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) a D Gn Gd Dc A E (charCap q J) h Nm x j hj
    (by rw [outer_at, data_at, size_at]; exact character_nonempty _ _ _ _)
    (by rw [outer_at, data_at, size_at]; exact character_degree _ _ _ _)
    hDc hE hA (by rw [cap_program]; exact cap_positive _ _) hh hhalf hD hGd hG
    (by rw [outer_at, data_at, size_at]; exact start)
    (by rw [outer_at, data_at, size_at, cap_program]
        exact fine_character_mesh c _ _ _ _ h Rn Rp Bp _ Nm x hq hBp hDc fitn fitp points)
    logs

/-- **Margin propagation for the product of the tables of all characters**, from the one-sided
bound of the root sum of the concatenated root list, with the mesh in the fine format. -/
theorem fine_margin_propagation_roots (c : PTm 2)
    (q J k kp a D Gn Gd Dc A E Ee Ek : PTm 1) (h Rn Rp Bp Nm x j : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hBp : Γ ⊢[PRAAx] le one Bp)
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (hG : Γ ⊢[PRAAx] le
      (inst1 A x*(succ (count (inst1 q x))*inst1 Ee x)*inst1 Gd x+inst1 Gn x*(inst1 E x*inst1 Ek x))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le ((Rp*inst1 Dc x+Bp)*num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*(Bp*inst1 Dc x)))
    (points : Γ ⊢[PRAAx] finePointSchema c h Rn Rp Bp Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c zero x))
      (inst1 a x) (inst1 D x))
    (roots : Γ ⊢[PRAAx] rootLogSchema charTableF charRootsF c
      (closedNum a D (transferNum (succ (count q)) A E Ee Ek Gn Gd) (transferDen E Ek Gd) Dc A E
        (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen E Ek Gd) E) (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) h (inst1 Ee x) (inst1 Ek x) (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c j x))
      (marginNum (inst1 a x) (inst1 D x)
        (inst1 A x*(succ (count (inst1 q x))*inst1 Ee x)*inst1 Gd x+
          inst1 Gn x*(inst1 E x*inst1 Ek x))
        (inst1 E x*inst1 Ek x*inst1 Gd x) (inst1 Dc x) (inst1 A x) (inst1 E x)
        (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))) j)
      (marginDen (inst1 D x) (inst1 E x*inst1 Ek x*inst1 Gd x) (inst1 E x) j) := by
  simpa only [characterTable, outer_at, data_at, size_at, cap_program] using
    family_margin_propagation_roots charTableF charRootsF c (ordinals (succ (count q)))
      (charData q J k kp) (succ (count q)) a D Gn Gd Dc A E (charCap q J) Ee Ek h Nm x j hj
    (by rw [outer_at, data_at, size_at]; exact character_nonempty _ _ _ _)
    (by rw [outer_at, data_at, size_at]; exact character_degree _ _ _ _)
    hDc hE hA (by rw [cap_program]; exact cap_positive _ _) hh hhalf hD hGd hEk
    (by rw [size_at]; exact hG)
    (by rw [outer_at, data_at, size_at]; exact start)
    (by rw [outer_at, data_at, size_at, cap_program]
        exact fine_character_mesh c _ _ _ _ h Rn Rp Bp _ Nm x hq hBp hDc fitn fitp points)
    roots

#print axioms fine_caps
#print axioms fit_of_eighths
#print axioms fine_point_at
#print axioms fine_of_point_schema
#print axioms fine_character_mesh
#print axioms fine_margin_propagation
#print axioms fine_margin_propagation_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionCaps
