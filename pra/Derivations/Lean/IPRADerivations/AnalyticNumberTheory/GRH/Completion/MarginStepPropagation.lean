import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepInduction

/-!
# Margin propagation of one table along a mesh

Data: a table `S(x)` (a program of the datum `x`), mesh points `c(i, x)` with `c(i+1, x) =
c(i, x) − h`, and a margin program `μ(i, x)/δ(i, x)`. The value program is
`tableValue S c (i, x) = S(x)(c(i, x))`, and `marginAt (tableValue S c) μ δ i x` is

    `|S(x)(c(i, x))| ≥ μ(i, x)/δ(i, x)`           (`MarginStepInduction.marginAt`).

Hypotheses at every `i < N` (`stageSchema`):

* `meshStage`: the step equation `c(i, x) − h = c(i+1, x)`, `c(i, x)` canonical, and the cap
  `|S(x)(c(i, x) + w)| ≤ M` on `|w| ≤ 1/Dc`;
* `decayStage`: `1 ≤ δ(i, x)`, `1 ≤ δ(i+1, x)` and the recursion inequality of the margin program

      `μ(i+1)/δ(i+1) ≤ (μ(i)·(Gd − Gn)·E² − 8·Dc²·M·A²·δ(i)·Gd)/(δ(i)·Gd·E²)`

  (cleared, with a truncated difference), that is `margin(i+1) ≤ margin(i)·(1 − Gn/Gd) −
  8·Dc²·M·(A/E)²`;

and the one-sided bound of the logarithmic derivative, which may use the margins to the right of
the point (`logSchema`): for every `i < N`, IF the margin holds at every `j ≤ i`, THEN

    `Re (h·S'(c(i, x))/S(c(i, x))) ≤ Gn/Gd`       (`logStage`).

* `table_step`: one step, from the stage hypotheses at `i`;
* `margin_propagation`: with the margin at `i = 0`, the margin at every `j ≤ N`
  (`MarginStepInduction.allBelow`);
* `margin_propagation_last`: the margin at `N`.

The constants `Dc`, `M`, `A/E ≥ |h|`, `Gn/Gd` are the same at every mesh point. A margin program
satisfying `decayStage` in closed form is in `MarginStepClosedForm`.

Not proved here (explicit hypotheses): the length of the table and `d ≥ 1`, the positivity of the
constants, `|h| ≤ A/E`, `2·Dc·A ≤ E`, `Gn ≤ Gd`, the margin at `i = 0`, `stageSchema` and
`logSchema`. In particular no upper bound of the real part of a logarithmic derivative is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepPropagation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalValueBounds (upper)
open GaussianRationalHorner (canonical evaluate qzero qmul)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalTranslation (evaluate_congr)
open ChartDictionaryAffine (centreCap)
open JoinNoGoOrder (lower_mono)
open MarginStepTable (margin_step)
open MarginStepInduction (marginAt allBelow stepSchema propagation propagation_last)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-! ### The value program of a table -/

/-- A program of the datum read in the variables `(index, datum)`. -/
def lift (t : PTm 1) : PTm 2 := Syn.subst ![var 1] t

theorem lift_at (t : PTm 1) (i x : PTm n) : inst2 (lift t) i x = inst1 t x := by
  simp only [lift, inst2, inst1, Syn.subst_subst]
  congr 1
  funext k
  fin_cases k
  simp

/-- `tableValue S c (i, x) = S(x)(c(i, x))`. -/
def tableValue (S : PTm 1) (c : PTm 2) : PTm 2 := evaluate (lift S) c

theorem table_value_at (S : PTm 1) (c : PTm 2) (i x : PTm n) :
    inst2 (tableValue S c) i x = evaluate (inst1 S x) (inst2 c i x) := by
  have e := lift_at S i x
  simp only [inst2] at e ⊢
  simp only [tableValue, GaussianRationalHorner.subst_evaluate, e]

/-! ### The hypotheses at one mesh point -/

/-- The step equation, the canonical point and the cap at the `i`-th mesh point. -/
def meshStage (S : PTm 1) (c : PTm 2) (h Dc M i x : PTm n) : Fm PTm n :=
  (qsub (inst2 c i x) h ≐ inst2 c (succ i) x) ⋏
  (canonical (inst2 c i x) ⋏ centreCap (inst1 S x) (inst2 c i x) one Dc M one)
ipra_subst meshStage

/-- Positive denominators and the recursion inequality of the margin program. -/
def decayStage (μ δ : PTm 2) (Dc A E M Gn Gd i x : PTm n) : Fm PTm n :=
  le one (inst2 δ i x) ⋏ (le one (inst2 δ (succ i) x) ⋏
    le (inst2 μ (succ i) x * (inst2 δ i x*Gd*(E*E)))
      (monus (inst2 μ i x * monus Gd Gn * (E*E)) (num 8*(Dc*Dc*M)*(A*A)*(inst2 δ i x*Gd)) *
        inst2 δ (succ i) x))
ipra_subst decayStage

/-- `Re (h·S'(c(i, x))/S(c(i, x))) ≤ Gn/Gd`. -/
def logStage (S : PTm 1) (c : PTm 2) (h Gn Gd i x : PTm n) : Fm PTm n :=
  upper (fstT (qmul h (quotient (deriv (inst1 S x) (inst2 c i x))
    (evaluate (inst1 S x) (inst2 c i x))))) (fstT (qzero : PTm n)) Gn Gd
ipra_subst logStage

/-- The mesh and decay hypotheses at every `i < N`. -/
def stageSchema (S : PTm 1) (c μ δ : PTm 2) (h Dc A E M Gn Gd N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    (meshStage S c (Syn.shift h) (Syn.shift Dc) (Syn.shift M) (var 0) (Syn.shift x) ⋏
      decayStage μ δ (Syn.shift Dc) (Syn.shift A) (Syn.shift E) (Syn.shift M) (Syn.shift Gn)
        (Syn.shift Gd) (var 0) (Syn.shift x)))
ipra_subst stageSchema [Syn.subst_shift, Syn.shift_subst]

theorem stage_at (S : PTm 1) (c μ δ : PTm 2) (h Dc A E M Gn Gd N x i : PTm n)
    (H : Γ ⊢[PRAAx] stageSchema S c μ δ h Dc A E M Gn Gd N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] meshStage S c h Dc M i x ⋏ decayStage μ δ Dc A E M Gn Gd i x := by
  ipra_elim H at i with [hi] using [stageSchema]

/-- For every `i < N`: the margins at all `j ≤ i` give the one-sided bound at the `i`-th point. -/
def logSchema (S : PTm 1) (c μ δ : PTm 2) (h Gn Gd N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ allBelow (tableValue S c) μ δ (var 0) (Syn.shift x) ⟶
    logStage S c (Syn.shift h) (Syn.shift Gn) (Syn.shift Gd) (var 0) (Syn.shift x))
ipra_subst logSchema [Syn.subst_shift, Syn.shift_subst]

theorem log_at (S : PTm 1) (c μ δ : PTm 2) (h Gn Gd N x i : PTm n)
    (H : Γ ⊢[PRAAx] logSchema S c μ δ h Gn Gd N x) (hi : Γ ⊢[PRAAx] lt i N)
    (below : Γ ⊢[PRAAx] allBelow (tableValue S c) μ δ i x) :
    Γ ⊢[PRAAx] logStage S c h Gn Gd i x := by
  ipra_elim H at i with [hi, below] using [logSchema]

/-! ### One step and the propagation -/

/-- **One step of the propagation.** -/
theorem table_step (S : PTm 1) (c μ δ : PTm 2) (d h Dc A E M Gn Gd i x : PTm n)
    (hS : Γ ⊢[PRAAx] length (inst1 S x) ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E) (hA : Γ ⊢[PRAAx] le one A)
    (hM : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] bounded h A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E) (hGd : Γ ⊢[PRAAx] le one Gd)
    (hG : Γ ⊢[PRAAx] le Gn Gd)
    (mesh : Γ ⊢[PRAAx] meshStage S c h Dc M i x)
    (decay : Γ ⊢[PRAAx] decayStage μ δ Dc A E M Gn Gd i x)
    (logb : Γ ⊢[PRAAx] logStage S c h Gn Gd i x)
    (low : Γ ⊢[PRAAx] marginAt (tableValue S c) μ δ i x) :
    Γ ⊢[PRAAx] marginAt (tableValue S c) μ δ (succ i) x := by
  unfold marginAt at low ⊢
  rw [table_value_at] at low ⊢
  have hδ : Γ ⊢[PRAAx] le one (inst2 δ i x) := decay.andE₁
  have raw := margin_step (inst1 S x) d (inst2 c i x) h Dc A E M (inst2 μ i x) (inst2 δ i x) Gn Gd
    hS hd mesh.andE₂.andE₁ hDc hE hA hM hh hhalf mesh.andE₂.andE₂ hδ hGd hG low logb
  exact lower_mono _ _ _ _ _
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hδ hGd) (Common.one_le_mul _ _ hE hE))
    decay.andE₂.andE₁
    (lower_congr (evaluate_congr (.eqRefl _) mesh.andE₁) (.eqRefl _) (.eqRefl _) raw)
    decay.andE₂.andE₂

/-- The step schema of the induction, from the stage and logarithmic-derivative schemas. -/
theorem table_step_schema (S : PTm 1) (c μ δ : PTm 2) (d h Dc A E M Gn Gd N x : PTm n)
    (hS : Γ ⊢[PRAAx] length (inst1 S x) ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E) (hA : Γ ⊢[PRAAx] le one A)
    (hM : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] bounded h A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E) (hGd : Γ ⊢[PRAAx] le one Gd)
    (hG : Γ ⊢[PRAAx] le Gn Gd)
    (stages : Γ ⊢[PRAAx] stageSchema S c μ δ h Dc A E M Gn Gd N x)
    (logs : Γ ⊢[PRAAx] logSchema S c μ δ h Gn Gd N x) :
    Γ ⊢[PRAAx] stepSchema (tableValue S c) μ δ N x := by
  unfold stepSchema
  ipra_enter [hlt, below] with [hS, hd, hDc, hE, hA, hM, hh, hhalf, hGd, hG, stages, logs]
    using [subst_length]
  have st := stage_at S c μ δ _ _ _ _ _ _ _ _ _ (var 0) stages hlt
  exact table_step S c μ δ _ _ _ _ _ _ _ _ (var 0) _ hS hd hDc hE hA hM hh hhalf hGd hG
    st.andE₁ st.andE₂ (log_at S c μ δ _ _ _ _ _ (var 0) logs hlt below)
    (MarginStepInduction.all_below_at _ _ _ _ _ (var 0) below (le_refl _))

/-- **Margin propagation along the mesh**: the margin at every `j ≤ N`. -/
theorem margin_propagation (S : PTm 1) (c μ δ : PTm 2) (d h Dc A E M Gn Gd N x : PTm n)
    (hS : Γ ⊢[PRAAx] length (inst1 S x) ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E) (hA : Γ ⊢[PRAAx] le one A)
    (hM : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] bounded h A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E) (hGd : Γ ⊢[PRAAx] le one Gd)
    (hG : Γ ⊢[PRAAx] le Gn Gd)
    (start : Γ ⊢[PRAAx] marginAt (tableValue S c) μ δ zero x)
    (stages : Γ ⊢[PRAAx] stageSchema S c μ δ h Dc A E M Gn Gd N x)
    (logs : Γ ⊢[PRAAx] logSchema S c μ δ h Gn Gd N x) :
    Γ ⊢[PRAAx] allBelow (tableValue S c) μ δ N x :=
  propagation _ μ δ N x start
    (table_step_schema S c μ δ d h Dc A E M Gn Gd N x hS hd hDc hE hA hM hh hhalf hGd hG stages
      logs)

/-- **Margin propagation, the last point**:
`|S(x)(c(N, x))| ≥ μ(N, x)/δ(N, x)`. -/
theorem margin_propagation_last (S : PTm 1) (c μ δ : PTm 2) (d h Dc A E M Gn Gd N x : PTm n)
    (hS : Γ ⊢[PRAAx] length (inst1 S x) ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E) (hA : Γ ⊢[PRAAx] le one A)
    (hM : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] bounded h A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E) (hGd : Γ ⊢[PRAAx] le one Gd)
    (hG : Γ ⊢[PRAAx] le Gn Gd)
    (start : Γ ⊢[PRAAx] marginAt (tableValue S c) μ δ zero x)
    (stages : Γ ⊢[PRAAx] stageSchema S c μ δ h Dc A E M Gn Gd N x)
    (logs : Γ ⊢[PRAAx] logSchema S c μ δ h Gn Gd N x) :
    Γ ⊢[PRAAx] lower (evaluate (inst1 S x) (inst2 c N x)) (inst2 μ N x) (inst2 δ N x) := by
  have h := propagation_last _ μ δ N x start
    (table_step_schema S c μ δ d h Dc A E M Gn Gd N x hS hd hDc hE hA hM hh hhalf hGd hG stages
      logs)
  unfold marginAt at h
  rw [table_value_at] at h
  exact h

#print axioms table_step
#print axioms margin_propagation
#print axioms margin_propagation_last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepPropagation
