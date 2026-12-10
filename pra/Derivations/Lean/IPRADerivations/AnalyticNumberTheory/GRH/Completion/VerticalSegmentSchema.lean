import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalBoundAbstract
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentVertex

/-!
# The positivity schema of a mesh from two-sided bounds of the root sum

Notation of `RealSegmentMargin`: the product table `P` of the `count q + 1` scheduled tables of
the characters modulo `q`, mesh points `c(i, x)`, the untwisted list
`L = append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)` of the model,
`Σ_u(z) = rootSum L z`, the antecedent `allBelow (tableValue (familyTable …) c) μ δ i x` (the
margins `|P(c(j, x))| ≥ μ(j, x)/δ(j, x)` at all `j ≤ i`), and the target

    `positivitySchema c μ δ q J k kp h Gn Gd Nm x`:
       for every `i < Nm`, `allBelow … i x` gives `Re (h·Σ_u(c(i, x))) ≤ Gn/Gd`.

Off the real axis the step `h` has no sign, so the input is a bound of the MODULUS of the root
sum (`VerticalBoundAbstract.window_two_sided` produces one at a single point).

## The hypothesis schema

`N`, `D` are terms of the outer context, hence independent of the index `i`.

* `twoSidedStage c q J k kp N D i x`: `|Σ_u(c(i, x))| ≤ N/D`;
* `twoSidedSchema c μ δ q J k kp N D Nm x`: for every `i < Nm`, IF
  `allBelow (tableValue (familyTable …) c) μ δ i x` THEN `twoSidedStage … i x`. The antecedent is
  the antecedent of `positivitySchema`, literally.

## Results (arbitrary terms, arbitrary context, arbitrary mesh program `c`)

* `two_sided_at`: the schema at one index;
* `positivity_of_two_sided`: `twoSidedSchema`, ANY Gaussian rational step `h` with `|h| ≤ A/E`
  and `(A/E)·(N/D) ≤ Gn/Gd` (cleared: `A·N·Gd ≤ Gn·(E·D)`) give
  `positivitySchema c μ δ q J k kp h Gn Gd Nm x` (`VerticalBoundAbstract.step_of_bound`);
* `positivity_unit_step`: for a step with `|h| ≤ 1/S` and any natural `Gn ≥ N/D`
  (`N ≤ Gn·D`): `positivitySchema … h Gn S`, the form `Gn/S` of `RealSegmentChoice`;
* `positivity_up`, `positivity_down`: the same for `h = upStep S` and `h = downStep S`.

Not proved here (explicit hypotheses): `twoSidedSchema` itself, i.e. the bound of the modulus of
the untwisted root sum at every mesh point, uniformly in `i`; `1 ≤ D`, `1 ≤ E` (`1 ≤ S`); the
bound of the step; the inequality between `Gn/Gd` and `(A/E)·(N/D)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentSchema

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append)
open RationalValueBounds (upper upper_mono)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GeneratedExponentTables (count)
open FarRightSums (ordinals untwistedRoots)
open MarginStepInduction (allBelow)
open MarginStepPropagation (tableValue)
open MarginFamilyPropagation (familyTable)
open MarginFamilyCharacters (charTableF charData)
open RealSegmentMargin (positivityStage positivitySchema subst_untwistedRoots)
open VerticalBoundAbstract (step_of_bound)
open VerticalSegmentVertex (upStep downStep up_step_bounded down_step_bounded)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The hypothesis schema -/

/-- `|rootSum (untwistedRoots ++ principal roots) (c(i, x))| ≤ N/D`. -/
def twoSidedStage (c : PTm 2) (q J k kp N D i x : PTm n) : Fm PTm n :=
  bounded
    (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
      (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
      (inst2 c i x)) N D
ipra_subst twoSidedStage [subst_untwistedRoots, subst_append, PrincipalTaylorSplit.subst_roots]

/-- **The two-sided input.** For every `i < Nm`: the margins of the product table at all `j ≤ i`
give the bound `N/D` of the modulus of the root sum of the untwisted list of the model at the
`i`-th mesh point, with `N`, `D` independent of `i`. -/
def twoSidedSchema (c μ δ : PTm 2) (q J k kp : PTm 1) (N D Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q))) c) μ δ (var 0) (Syn.shift x) ⟶
    twoSidedStage c (inst1 q (Syn.shift x)) (inst1 J (Syn.shift x)) (inst1 k (Syn.shift x))
      (inst1 kp (Syn.shift x)) (Syn.shift N) (Syn.shift D) (var 0) (Syn.shift x))
ipra_subst twoSidedSchema [Syn.subst_shift, Syn.shift_subst]

theorem two_sided_at (c μ δ : PTm 2) (q J k kp : PTm 1) {N D Nm x i : PTm n}
    (H : Γ ⊢[PRAAx] twoSidedSchema c μ δ q J k kp N D Nm x) (hi : Γ ⊢[PRAAx] lt i Nm)
    (below : Γ ⊢[PRAAx] allBelow (tableValue (familyTable charTableF (ordinals (succ (count q)))
      (charData q J k kp) (succ (count q))) c) μ δ i x) :
    Γ ⊢[PRAAx] twoSidedStage c (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) N D i x := by
  ipra_elim H at i with [hi, below] using [twoSidedSchema]

/-! ### The positivity schema -/

/-- One mesh point: the bound of the modulus of the root sum gives the positivity stage for any
step. -/
theorem stage_of_two_sided (c : PTm 2) (q J k kp h N D A E Gn Gd i x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hG : Γ ⊢[PRAAx] le (A*N*Gd) (Gn*(E*D)))
    (st : Γ ⊢[PRAAx] twoSidedStage c q J k kp N D i x) :
    Γ ⊢[PRAAx] positivityStage c q J k kp h Gn Gd i x :=
  upper_mono _ _ (A*N) (E*D) Gn Gd (Common.one_le_mul _ _ hE hD)
    (step_of_bound h _ N D A E hD hE hh st) hG

/-- **`positivitySchema` from the two-sided bounds**, for any step `h` with `|h| ≤ A/E` and
`(A/E)·(N/D) ≤ Gn/Gd`. -/
theorem positivity_of_two_sided (c μ δ : PTm 2) (q J k kp : PTm 1)
    {h N D A E Gn Gd Nm x : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hG : Γ ⊢[PRAAx] le (A*N*Gd) (Gn*(E*D)))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema c μ δ q J k kp N D Nm x) :
    Γ ⊢[PRAAx] positivitySchema c μ δ q J k kp h Gn Gd Nm x := by
  unfold positivitySchema
  ipra_enter [hlt, below] with [hD, hE, hh, hG, bounds]
  exact stage_of_two_sided c _ _ _ _ _ _ _ _ _ _ _ _ _ hD hE hh hG
    (two_sided_at c μ δ q J k kp bounds hlt below)

/-- **`positivitySchema` in the form `Gn/S`** for a step with `|h| ≤ 1/S` and any natural
`Gn ≥ N/D`. -/
theorem positivity_unit_step (c μ δ : PTm 2) (q J k kp : PTm 1) {h N D S Gn Nm x : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (hh : Γ ⊢[PRAAx] bounded h one S) (hG : Γ ⊢[PRAAx] le N (Gn*D))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema c μ δ q J k kp N D Nm x) :
    Γ ⊢[PRAAx] positivitySchema c μ δ q J k kp h Gn S Nm x :=
  positivity_of_two_sided c μ δ q J k kp hD hS hh (by ipra_le 𝔞 S * sl hG) bounds

/-- **`positivitySchema` for the step up.** -/
theorem positivity_up (c μ δ : PTm 2) (q J k kp : PTm 1) {N D S Gn Nm x : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S) (hG : Γ ⊢[PRAAx] le N (Gn*D))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema c μ δ q J k kp N D Nm x) :
    Γ ⊢[PRAAx] positivitySchema c μ δ q J k kp (upStep S) Gn S Nm x :=
  positivity_unit_step c μ δ q J k kp hD hS (up_step_bounded S hS) hG bounds

/-- **`positivitySchema` for the step down.** -/
theorem positivity_down (c μ δ : PTm 2) (q J k kp : PTm 1) {N D S Gn Nm x : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S) (hG : Γ ⊢[PRAAx] le N (Gn*D))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema c μ δ q J k kp N D Nm x) :
    Γ ⊢[PRAAx] positivitySchema c μ δ q J k kp (downStep S) Gn S Nm x :=
  positivity_unit_step c μ δ q J k kp hD hS (down_step_bounded S hS) hG bounds

#print axioms two_sided_at
#print axioms stage_of_two_sided
#print axioms positivity_of_two_sided
#print axioms positivity_unit_step
#print axioms positivity_up
#print axioms positivity_down

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentSchema
