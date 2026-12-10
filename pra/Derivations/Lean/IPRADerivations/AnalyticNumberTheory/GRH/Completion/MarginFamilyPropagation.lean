import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepClosedForm

/-!
# Margin propagation for the product table of a family

Data, all programs of one datum `x`: a family of tables `S_o = block inner outer(x) y(x) o`,
`o < N(x)`, its product table `P = familyProduct inner outer(x) y(x) N(x)` (`familyTable`), mesh
points `c(i, x)` with `c(i+1, x) = c(i, x) − h`, and constants `a, D, Gn, Gd, Dc, A, E, M` (programs
of `x`, independent of the index `i`).

Hypotheses at every mesh index `i < Nm` (`familyMeshSchema`): the step equation, `c(i, x)`
canonical, and the common cap `|S_o(c(i, x) + w)| ≤ M` on `|w| ≤ 1/Dc` for every `o < N`
(`MarginFamilyCap.capBlocks`).

* `family_margin_propagation`: from the start `|P(c(0, x))| ≥ a/D` and, for every `i < Nm`, the
  one-sided bound

      `Re (h·Σ_{o<N} S_o'(c(i, x))/S_o(c(i, x))) ≤ Gn/Gd`

  under the margins at all `j ≤ i` (`familyLogSchema`), the margin at every `j ≤ Nm`:

      `|P(c(j, x))| ≥ (a/D)·(1 − Gn/Gd)^j − j·8·Dc²·M^N·(A/E)²`

  as `marginNum(j)/marginDen(j)` of `MarginStepClosedForm`, with the cap `M^N`.
  It is NOT `MarginStepClosedForm.margin_propagation_closed` applied to `P`: that theorem asks for
  the bound of `Re (h·P'/P)`, and passing from the sum to `P'/P` under the binder of its schema
  would need the factors to be invertible, which fails when the margin program has reached zero.
  The induction is repeated with `MarginFamilyStep.family_margin_step`, which treats the spent
  margin separately.
* `family_margin_propagation_roots`: the same from the root sums. For every `i < Nm`, under the
  margins at all `j ≤ i` (`rootLogSchema`): each `S_o'/S_o` is within `Ee/Ek` of the root sum of the
  list `block innerR outer y o` at `c(i, x)` (`MarginFamilyStep.closeBlocks`), and

      `Re (h·Σ_{r ∈ fold innerR outer y N} 1/(c(i, x) − r)) ≤ Gn/Gd`.

  The conclusion is the closed form with `Gn/Gd` replaced by
  `(A·N·Ee·Gd + Gn·E·Ek)/(E·Ek·Gd)`.

Not proved here (explicit hypotheses): `nonemptyBlocks`, degree `≥ 1`, positivity of the
constants, `|h| ≤ A/E`, `2·Dc·A ≤ E`, `Gn ≤ Gd` (transferred form for the root sums), the start,
`familyMeshSchema`, and `familyLogSchema` / `rootLogSchema`. No one-sided bound and no closeness of
a table to its root list is derived here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyPropagation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length block subst_block fold
  subst_fold)
open RationalValueBounds (upper)
open GaussianRationalHorner (canonical evaluate qzero qmul)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open JoinNoGoOrder (lower_mono)
open FarRightConcat (blockData)
open MarginStepTable (log_bound_transfer)
open MarginStepInduction (marginAt allBelow stepSchema propagation all_below_at)
open MarginStepPropagation (tableValue table_value_at decayStage)
open MarginStepClosedForm (marginNum marginDen closedNum closedDen closed_num_at closed_den_at
  closed_decay_stage closed_start)
open MarginFamilyTable (familyProduct subst_familyProduct degreeSum nonemptyBlocks value_congr)
open MarginFamilyCap (capBlocks subst_capBlocks)
open MarginFamilyLog (familyLogBody)
open MarginFamilyStep (family_margin_step closeBlocks subst_closeBlocks family_log_against_roots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The product table as a program of the datum -/

/-- The product table of the family whose list, datum and size are programs of one datum. -/
def familyTable (inner : PR 2) (outer y N : PTm 1) : PTm 1 := familyProduct inner outer y N

theorem family_table_at (inner : PR 2) (outer y N : PTm 1) (x : PTm n) :
    inst1 (familyTable inner outer y N) x =
      familyProduct inner (inst1 outer x) (inst1 y x) (inst1 N x) := by
  simp [familyTable, inst1]

theorem cap_program_at (M N : PTm 1) (x : PTm n) :
    inst1 (pw M N) x = pw (inst1 M x) (inst1 N x) := by
  simp [inst1]

/-! ### The hypotheses at one mesh point -/

/-- The step equation, the canonical point and the caps of all tables at the `i`-th mesh
point. -/
def familyMesh (inner : PR 2) (c : PTm 2) (outer y N h Dc M i x : PTm n) : Fm PTm n :=
  (qsub (inst2 c i x) h ≐ inst2 c (succ i) x) ⋏
  (canonical (inst2 c i x) ⋏ capBlocks inner outer y N (inst2 c i x) one Dc M)
ipra_subst familyMesh

/-- `familyMesh` at every `i < Nm`. -/
def familyMeshSchema (inner : PR 2) (c : PTm 2) (outer y N h Dc M Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    familyMesh inner c (Syn.shift outer) (Syn.shift y) (Syn.shift N) (Syn.shift h) (Syn.shift Dc)
      (Syn.shift M) (var 0) (Syn.shift x))
ipra_subst familyMeshSchema [Syn.subst_shift, Syn.shift_subst]

theorem family_mesh_at (inner : PR 2) (c : PTm 2) (outer y N h Dc M Nm x i : PTm n)
    (H : Γ ⊢[PRAAx] familyMeshSchema inner c outer y N h Dc M Nm x) (hi : Γ ⊢[PRAAx] lt i Nm) :
    Γ ⊢[PRAAx] familyMesh inner c outer y N h Dc M i x := by
  ipra_elim H at i with [hi] using [familyMeshSchema]

/-- `Re (h·Σ_{o<N} S_o'(c(i, x))/S_o(c(i, x))) ≤ Gn/Gd`. -/
def familyLogStage (inner : PR 2) (c : PTm 2) (outer y N h Gn Gd i x : PTm n) : Fm PTm n :=
  upper (fstT (qmul h (GaussianRationalFiniteSum.sum (familyLogBody inner) N
    (blockData outer y (inst2 c i x))))) (fstT (qzero : PTm n)) Gn Gd
ipra_subst familyLogStage

/-- For every `i < Nm`: the margins of the product at all `j ≤ i` give the one-sided bound of the
sum at the `i`-th mesh point. -/
def familyLogSchema (inner : PR 2) (c μ δ : PTm 2) (outer y N : PTm 1) (h Gn Gd Nm x : PTm n) :
    Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable inner outer y N) c) μ δ (var 0) (Syn.shift x) ⟶
    familyLogStage inner c (inst1 outer (Syn.shift x)) (inst1 y (Syn.shift x))
      (inst1 N (Syn.shift x)) (Syn.shift h) (Syn.shift Gn) (Syn.shift Gd) (var 0) (Syn.shift x))
ipra_subst familyLogSchema [Syn.subst_shift, Syn.shift_subst]

theorem family_log_at (inner : PR 2) (c μ δ : PTm 2) (outer y N : PTm 1) (h Gn Gd Nm x i : PTm n)
    (H : Γ ⊢[PRAAx] familyLogSchema inner c μ δ outer y N h Gn Gd Nm x)
    (hi : Γ ⊢[PRAAx] lt i Nm)
    (below : Γ ⊢[PRAAx] allBelow (tableValue (familyTable inner outer y N) c) μ δ i x) :
    Γ ⊢[PRAAx] familyLogStage inner c (inst1 outer x) (inst1 y x) (inst1 N x) h Gn Gd i x := by
  ipra_elim H at i with [hi, below] using [familyLogSchema]

/-! ### One step -/

/-- **One step of the propagation**, for an arbitrary margin program satisfying the recursion
inequality with the cap `M^N`. -/
theorem family_step (inner : PR 2) (c μ δ : PTm 2) (outer y N : PTm 1)
    (h Dc A E M Gn Gd i x : PTm n)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner (inst1 outer x) (inst1 y x) (inst1 N x))
    (hd : Γ ⊢[PRAAx] le one (degreeSum inner (inst1 outer x) (inst1 y x) (inst1 N x)))
    (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E) (hA : Γ ⊢[PRAAx] le one A)
    (hM : Γ ⊢[PRAAx] le one M) (hh : Γ ⊢[PRAAx] bounded h A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E) (hGd : Γ ⊢[PRAAx] le one Gd)
    (hG : Γ ⊢[PRAAx] le Gn Gd)
    (mesh : Γ ⊢[PRAAx] familyMesh inner c (inst1 outer x) (inst1 y x) (inst1 N x) h Dc M i x)
    (decay : Γ ⊢[PRAAx] decayStage μ δ Dc A E (pw M (inst1 N x)) Gn Gd i x)
    (logb : Γ ⊢[PRAAx] familyLogStage inner c (inst1 outer x) (inst1 y x) (inst1 N x) h Gn Gd i x)
    (low : Γ ⊢[PRAAx] marginAt (tableValue (familyTable inner outer y N) c) μ δ i x) :
    Γ ⊢[PRAAx] marginAt (tableValue (familyTable inner outer y N) c) μ δ (succ i) x := by
  unfold marginAt at low ⊢
  rw [table_value_at, family_table_at] at low ⊢
  have hδ : Γ ⊢[PRAAx] le one (inst2 δ i x) := decay.andE₁
  have raw := family_margin_step inner (inst1 outer x) (inst1 y x) (inst1 N x) (inst2 c i x) h Dc
    A E M (inst2 μ i x) (inst2 δ i x) Gn Gd ne hd mesh.andE₂.andE₁ hDc hE hA hM hh hhalf
    mesh.andE₂.andE₂ hδ hGd hG low logb
  exact lower_mono _ _ _ _ _
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hδ hGd) (Common.one_le_mul _ _ hE hE))
    decay.andE₂.andE₁
    (lower_congr (value_congr (.eqRefl _) mesh.andE₁) (.eqRefl _) (.eqRefl _) raw)
    decay.andE₂.andE₂

/-- The step schema of the induction for the closed-form margin program. -/
theorem family_closed_step (inner : PR 2) (c : PTm 2) (outer y N a D Gn Gd Dc A E M : PTm 1)
    (h Nm x : PTm n)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner (inst1 outer x) (inst1 y x) (inst1 N x))
    (hd : Γ ⊢[PRAAx] le one (degreeSum inner (inst1 outer x) (inst1 y x) (inst1 N x)))
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x)) (hM : Γ ⊢[PRAAx] le one (inst1 M x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le (inst1 Gn x) (inst1 Gd x))
    (mesh : Γ ⊢[PRAAx] familyMeshSchema inner c (inst1 outer x) (inst1 y x) (inst1 N x) h
      (inst1 Dc x) (inst1 M x) Nm x)
    (logs : Γ ⊢[PRAAx] familyLogSchema inner c (closedNum a D Gn Gd Dc A E (pw M N))
      (closedDen D Gd E) outer y N h (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] stepSchema (tableValue (familyTable inner outer y N) c)
      (closedNum a D Gn Gd Dc A E (pw M N)) (closedDen D Gd E) Nm x := by
  unfold stepSchema
  ipra_enter [hlt, below] with [ne, hd, hDc, hE, hA, hM, hh, hhalf, hD, hGd, hG, mesh, logs]
  have dec := closed_decay_stage a D Gn Gd Dc A E (pw M N) (var 0) _ hD hGd hE hG
  rw [cap_program_at] at dec
  exact family_step inner c _ _ outer y N _ _ _ _ _ _ _ (var 0) _ ne hd hDc hE hA hM hh hhalf hGd
    hG (family_mesh_at inner c _ _ _ _ _ _ _ _ (var 0) mesh hlt) dec
    (family_log_at inner c _ _ outer y N _ _ _ _ _ (var 0) logs hlt below)
    (all_below_at _ _ _ _ _ (var 0) below (le_refl _))

/-! ### The propagation -/

/-- **Margin propagation for the product table of a family**, closed form, at every mesh index
`j ≤ Nm`. -/
theorem family_margin_propagation (inner : PR 2) (c : PTm 2)
    (outer y N a D Gn Gd Dc A E M : PTm 1) (h Nm x j : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner (inst1 outer x) (inst1 y x) (inst1 N x))
    (hd : Γ ⊢[PRAAx] le one (degreeSum inner (inst1 outer x) (inst1 y x) (inst1 N x)))
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x)) (hM : Γ ⊢[PRAAx] le one (inst1 M x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le (inst1 Gn x) (inst1 Gd x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (familyProduct inner (inst1 outer x) (inst1 y x) (inst1 N x)) (inst2 c zero x))
      (inst1 a x) (inst1 D x))
    (mesh : Γ ⊢[PRAAx] familyMeshSchema inner c (inst1 outer x) (inst1 y x) (inst1 N x) h
      (inst1 Dc x) (inst1 M x) Nm x)
    (logs : Γ ⊢[PRAAx] familyLogSchema inner c (closedNum a D Gn Gd Dc A E (pw M N))
      (closedDen D Gd E) outer y N h (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (familyProduct inner (inst1 outer x) (inst1 y x) (inst1 N x)) (inst2 c j x))
      (marginNum (inst1 a x) (inst1 D x) (inst1 Gn x) (inst1 Gd x) (inst1 Dc x) (inst1 A x)
        (inst1 E x) (pw (inst1 M x) (inst1 N x)) j)
      (marginDen (inst1 D x) (inst1 Gd x) (inst1 E x) j) := by
  have start' : Γ ⊢[PRAAx] lower
      (evaluate (inst1 (familyTable inner outer y N) x) (inst2 c zero x)) (inst1 a x)
      (inst1 D x) := by
    rw [family_table_at]; exact start
  have all := propagation _ _ _ Nm x
    (closed_start (familyTable inner outer y N) c a D Gn Gd Dc A E (pw M N) x hD hGd hE start')
    (family_closed_step inner c outer y N a D Gn Gd Dc A E M h Nm x ne hd hDc hE hA hM hh hhalf
      hD hGd hG mesh logs)
  have r := all_below_at _ _ _ Nm x j all hj
  unfold marginAt at r
  rw [table_value_at, family_table_at, closed_num_at, closed_den_at, cap_program_at] at r
  exact r

/-! ### The propagation from the root sums -/

/-- At the `i`-th mesh point: every table is within `Ee/Ek` of the root sum of its list, and
`Re (h·(root sum of the concatenated list)) ≤ Gn/Gd`. -/
def rootLogStage (inner innerR : PR 2) (c : PTm 2) (outer y N h Ee Ek Gn Gd i x : PTm n) :
    Fm PTm n :=
  closeBlocks inner innerR outer y N (inst2 c i x) Ee Ek ⋏
  upper (fstT (qmul h (rootSum (fold innerR outer y N) (length (fold innerR outer y N))
    (inst2 c i x)))) (fstT (qzero : PTm n)) Gn Gd
ipra_subst rootLogStage

/-- For every `i < Nm`: the margins of the product at all `j ≤ i` give `rootLogStage` at `i`. -/
def rootLogSchema (inner innerR : PR 2) (c μ δ : PTm 2) (outer y N : PTm 1)
    (h Ee Ek Gn Gd Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable inner outer y N) c) μ δ (var 0) (Syn.shift x) ⟶
    rootLogStage inner innerR c (inst1 outer (Syn.shift x)) (inst1 y (Syn.shift x))
      (inst1 N (Syn.shift x)) (Syn.shift h) (Syn.shift Ee) (Syn.shift Ek) (Syn.shift Gn)
      (Syn.shift Gd) (var 0) (Syn.shift x))
ipra_subst rootLogSchema [Syn.subst_shift, Syn.shift_subst]

theorem root_log_at (inner innerR : PR 2) (c μ δ : PTm 2) (outer y N : PTm 1)
    (h Ee Ek Gn Gd Nm x i : PTm n)
    (H : Γ ⊢[PRAAx] rootLogSchema inner innerR c μ δ outer y N h Ee Ek Gn Gd Nm x)
    (hi : Γ ⊢[PRAAx] lt i Nm)
    (below : Γ ⊢[PRAAx] allBelow (tableValue (familyTable inner outer y N) c) μ δ i x) :
    Γ ⊢[PRAAx] rootLogStage inner innerR c (inst1 outer x) (inst1 y x) (inst1 N x) h Ee Ek Gn Gd
      i x := by
  ipra_elim H at i with [hi, below] using [rootLogSchema]

/-- The numerator of the transferred one-sided bound, as a program of the datum. -/
def transferNum (N A E Ee Ek Gn Gd : PTm 1) : PTm 1 := A*(N*Ee)*Gd+Gn*(E*Ek)

/-- The denominator of the transferred one-sided bound. -/
def transferDen (E Ek Gd : PTm 1) : PTm 1 := E*Ek*Gd

theorem transfer_num_at (N A E Ee Ek Gn Gd : PTm 1) (x : PTm n) :
    inst1 (transferNum N A E Ee Ek Gn Gd) x =
      inst1 A x*(inst1 N x*inst1 Ee x)*inst1 Gd x+inst1 Gn x*(inst1 E x*inst1 Ek x) := by
  simp [transferNum, inst1]

theorem transfer_den_at (E Ek Gd : PTm 1) (x : PTm n) :
    inst1 (transferDen E Ek Gd) x = inst1 E x*inst1 Ek x*inst1 Gd x := by
  simp [transferDen, inst1]

/-- The schema of the sums from the schema of the root sums. -/
theorem log_schema_of_roots (inner innerR : PR 2) (c μ δ : PTm 2)
    (outer y N A E Ee Ek Gn Gd : PTm 1) (h Nm x : PTm n)
    (hE : Γ ⊢[PRAAx] le one (inst1 E x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (roots : Γ ⊢[PRAAx] rootLogSchema inner innerR c μ δ outer y N h (inst1 Ee x) (inst1 Ek x)
      (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] familyLogSchema inner c μ δ outer y N h
      (inst1 (transferNum N A E Ee Ek Gn Gd) x) (inst1 (transferDen E Ek Gd) x) Nm x := by
  rw [transfer_num_at, transfer_den_at]
  unfold familyLogSchema
  ipra_enter [hlt, below] with [hE, hEk, hh, roots]
  have st := root_log_at inner innerR c μ δ outer y N _ _ _ _ _ _ _ (var 0) roots hlt below
  unfold familyLogStage
  exact log_bound_transfer _ _ _ _ _ _ _ _ _ hE hEk hh
    (family_log_against_roots inner innerR _ _ _ _ _ _ hEk st.andE₁) st.andE₂

/-- **Margin propagation from the root sums of the concatenated list**, closed form, at every
mesh index `j ≤ Nm`. -/
theorem family_margin_propagation_roots (inner innerR : PR 2) (c : PTm 2)
    (outer y N a D Gn Gd Dc A E M Ee Ek : PTm 1) (h Nm x j : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner (inst1 outer x) (inst1 y x) (inst1 N x))
    (hd : Γ ⊢[PRAAx] le one (degreeSum inner (inst1 outer x) (inst1 y x) (inst1 N x)))
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x)) (hM : Γ ⊢[PRAAx] le one (inst1 M x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (hG : Γ ⊢[PRAAx] le
      (inst1 A x*(inst1 N x*inst1 Ee x)*inst1 Gd x+inst1 Gn x*(inst1 E x*inst1 Ek x))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (familyProduct inner (inst1 outer x) (inst1 y x) (inst1 N x)) (inst2 c zero x))
      (inst1 a x) (inst1 D x))
    (mesh : Γ ⊢[PRAAx] familyMeshSchema inner c (inst1 outer x) (inst1 y x) (inst1 N x) h
      (inst1 Dc x) (inst1 M x) Nm x)
    (roots : Γ ⊢[PRAAx] rootLogSchema inner innerR c
      (closedNum a D (transferNum N A E Ee Ek Gn Gd) (transferDen E Ek Gd) Dc A E (pw M N))
      (closedDen D (transferDen E Ek Gd) E) outer y N h (inst1 Ee x) (inst1 Ek x) (inst1 Gn x)
      (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (familyProduct inner (inst1 outer x) (inst1 y x) (inst1 N x)) (inst2 c j x))
      (marginNum (inst1 a x) (inst1 D x)
        (inst1 A x*(inst1 N x*inst1 Ee x)*inst1 Gd x+inst1 Gn x*(inst1 E x*inst1 Ek x))
        (inst1 E x*inst1 Ek x*inst1 Gd x) (inst1 Dc x) (inst1 A x) (inst1 E x)
        (pw (inst1 M x) (inst1 N x)) j)
      (marginDen (inst1 D x) (inst1 E x*inst1 Ek x*inst1 Gd x) (inst1 E x) j) := by
  have hGd' : Γ ⊢[PRAAx] le one (inst1 (transferDen E Ek Gd) x) := by
    rw [transfer_den_at]
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ hE hEk) hGd
  have hG' : Γ ⊢[PRAAx] le (inst1 (transferNum N A E Ee Ek Gn Gd) x)
      (inst1 (transferDen E Ek Gd) x) := by
    rw [transfer_num_at, transfer_den_at]; exact hG
  have r := family_margin_propagation inner c outer y N a D (transferNum N A E Ee Ek Gn Gd)
    (transferDen E Ek Gd) Dc A E M h Nm x j hj ne hd hDc hE hA hM hh hhalf hD hGd' hG' start mesh
    (log_schema_of_roots inner innerR c _ _ outer y N A E Ee Ek Gn Gd h Nm x hE hEk hh roots)
  rw [transfer_num_at, transfer_den_at] at r
  exact r

#print axioms family_step
#print axioms family_margin_propagation
#print axioms family_margin_propagation_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyPropagation
