import Mathlib.Order.Zorn
import Mathlib.Basic.Countable.Basic
import ConciseIPRA.Semantics
import IPRADerivations.Foundations.NegativeTranslation
import IPRADerivations.Core.Evaluation

/-!
# First-order completeness and countable Henkin models for iPRA

Proves first-order completeness of `iPRA` (and classical `PRA`) with respect to countable models
`PRAModel`:

* `PRAModel`: a countable nonempty domain `V` equipped with a `TermModel PTm V` validating every
  axiom of `PRAAx`, including quantifier-free induction.
* `PRAModel.standard_or_nonstandard`: every element of a `PRAModel` is either a standard numeral
  `M.numVal k` or a nonstandard element `M.Nonstandard x` lying strictly above all standard
  numerals.
* `cpra_of_models`, `cpra_of_models_open`: completeness of `CPRAAx` with respect to countable
  `PRAModel`s, constructed via an extended constant language `CTm`, Henkin witness extension by
  constant-to-variable replacement (`consistent_add_henkin`), Zorn maximal consistent extension, and
  quotient term model + Truth Lemma.
* `pra_of_models`, `pra_of_models_open`: for `Retained` formulas (`QF` formulas closed under `∧`, `→`,
  `∀` — including `RiemannIPRA.RH`, `RiemannIPRA.GRH`, `RiemannIPRA.ERH`), semantic truth in all
  countable `PRAModel`s yields existence of an intuitionistic `Prf PRAAx` derivation via
  `NegativeTranslation.retained_transfer`.
* `pra_of_nonstandard_and_standard`: for a quantifier-free 1-variable formula `θ`, closed `iPRA`
  provability at every standard numeral together with truth at every nonstandard element of every
  countable `PRAModel` yields existence of a derivation `[] ⊢[PRAAx] Fm.all θ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Foundations.ModelCompleteness

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open Syn
open scoped Fm
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx Retained retained_transfer)

/-! ## Countable models of iPRA -/

/-- A countable first-order model of `iPRA`. -/
structure PRAModel where
  V : Type
  nonempty : Nonempty V
  countable : Countable V
  tm : TermModel PTm V
  valid : ∀ {k : ℕ} {a : Fm PTm k}, PRAAx k a → ∀ e : Fin k → V, tm.Holds a e

attribute [instance] PRAModel.nonempty PRAModel.countable

namespace PRAModel

theorem sound (M : PRAModel) {k : ℕ} {Γ : List (Fm PTm k)} {a : Fm PTm k}
    (h : Γ ⊢[PRAAx] a) (e : Fin k → M.V) (hΓ : ∀ b ∈ Γ, M.tm.Holds b e) :
    M.tm.Holds a e :=
  M.tm.sound M.valid h e hΓ

/-- Interpretation of the closed numeral `num k` inside `M`. -/
def numVal (M : PRAModel) (k : ℕ) : M.V :=
  M.tm.eval (num k : PTm 0) Fin.elim0

/-- An element of `M` is nonstandard when it lies strictly above every standard numeral. -/
def Nonstandard (M : PRAModel) (x : M.V) : Prop :=
  ∀ k : ℕ, M.tm.Holds (lt (num k : PTm 1) (var 0)) ![x]

theorem eval_num_one (M : PRAModel) (k : ℕ) (x : M.V) :
    M.tm.eval (num k : PTm 1) ![x] = M.numVal k := by
  have hsub : (num k : PTm 1) = Syn.subst Fin.elim0 (num k : PTm 0) :=
    (PTm.subst_num Fin.elim0 k).symm
  rw [hsub, M.tm.eval_subst]
  have helim : (fun i : Fin 0 => M.tm.eval (Fin.elim0 i) ![x]) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [helim]
  rfl

/-- Every element of a model of `iPRA` is either a standard numeral or nonstandard. -/
theorem standard_or_nonstandard (M : PRAModel) (x : M.V) :
    (∃ k : ℕ, x = M.numVal k) ∨ M.Nonstandard x := by
  by_cases h : ∃ k : ℕ, x = M.numVal k
  · exact Or.inl h
  · refine Or.inr fun k => ?_
    induction k with
    | zero =>
      have prf : ([] : List (Fm PTm 1)) ⊢[PRAAx]
          lt (num 0) (var 0) ⋎ (num 0 ≐ var 0) :=
        lt_or_eq_of_le (zero_le (var 0))
      rcases M.sound prf ![x] (by simp) with hlt | heq
      · exact hlt
      · change M.tm.eval (num 0 : PTm 1) ![x] = M.tm.eval (var 0) ![x] at heq
        rw [M.eval_num_one, M.tm.eval_var] at heq
        exact False.elim (h ⟨0, heq.symm⟩)
    | succ k ih =>
      have prf : [lt (num k : PTm 1) (var 0)] ⊢[PRAAx]
          lt (num (k + 1)) (var 0) ⋎ (num (k + 1) ≐ var 0) :=
        lt_or_eq_of_le (Prf.hyp0 : [le (num (k + 1) : PTm 1) (var 0)] ⊢[PRAAx] le (num (k + 1)) (var 0))
      rcases M.sound prf ![x] (by simpa using ih) with hlt | heq
      · exact hlt
      · change M.tm.eval (num (k + 1) : PTm 1) ![x] = M.tm.eval (var 0) ![x] at heq
        rw [M.eval_num_one, M.tm.eval_var] at heq
        exact False.elim (h ⟨k + 1, heq.symm⟩)

end PRAModel

/-! ## Countable constant extension and Henkin calculus `CPRAExt` -/

/-- Terms of `PR` extended with a countable supply of fresh constant symbols `const c`. -/
inductive CTm (n : ℕ) : Type
  | var (i : Fin n) : CTm n
  | const (c : ℕ) : CTm n
  | app {k : ℕ} (f : PR k) (ts : Fin k → CTm n) : CTm n

namespace CTm

variable {n m k : ℕ}

/-- Simultaneous substitution for `CTm`. -/
def sub (σ : Fin n → CTm m) : CTm n → CTm m
  | var i => σ i
  | const c => const c
  | app f ts => app f (fun i => sub σ (ts i))

theorem sub_var (t : CTm n) : sub var t = t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ih => simp [sub, ih]

theorem sub_sub (σ : Fin n → CTm m) (τ : Fin m → CTm k) (t : CTm n) :
    sub τ (sub σ t) = sub (fun i => sub τ (σ i)) t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ih => simp [sub, ih]

instance : Syn CTm where
  var := CTm.var
  subst := CTm.sub
  subst_var _ _ := rfl
  subst_id := sub_var
  subst_subst := sub_sub

@[simp] theorem var_eq (i : Fin n) : (var i : CTm n) = Syn.var i := rfl

@[simp] theorem subst_app (σ : Fin n → CTm m) (f : PR k) (ts : Fin k → CTm n) :
    Syn.subst σ (app f ts) = app f (fun i => Syn.subst σ (ts i)) := rfl

@[simp] theorem subst_const (σ : Fin n → CTm m) (c : ℕ) :
    Syn.subst σ (const c : CTm n) = const c := rfl

@[simp] theorem shift_const (c : ℕ) :
    Syn.shift (const c : CTm n) = const c := rfl

end CTm

/-- Embed `PTm n` into `CTm n`. -/
def embedTerm {n : ℕ} : PTm n → CTm n
  | .var i => .var i
  | .app f ts => .app f (fun i => embedTerm (ts i))

/-- Embed `Fm PTm n` into `Fm CTm n`. -/
def embedFm : {n : ℕ} → Fm PTm n → Fm CTm n
  | _, .eq s t => .eq (embedTerm s) (embedTerm t)
  | _, .bot => .bot
  | _, .and φ ψ => .and (embedFm φ) (embedFm ψ)
  | _, .or φ ψ => .or (embedFm φ) (embedFm ψ)
  | _, .imp φ ψ => .imp (embedFm φ) (embedFm ψ)
  | _, .all φ => .all (embedFm φ)
  | _, .ex φ => .ex (embedFm φ)

@[simp] theorem embedTerm_var {n : ℕ} (i : Fin n) :
    embedTerm (PTm.var i) = CTm.var i := rfl

@[simp] theorem embedTerm_app {n k : ℕ} (f : PR k) (ts : Fin k → PTm n) :
    embedTerm (PTm.app f ts) = CTm.app f (fun i => embedTerm (ts i)) := rfl

theorem embedTerm_subst {n m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    embedTerm (Syn.subst σ t) = Syn.subst (fun i => embedTerm (σ i)) (embedTerm t) := by
  induction t with
  | var _ => rfl
  | app _ _ ih => simp [ih]

theorem embedTerm_shift {n : ℕ} (t : PTm n) :
    embedTerm (Syn.shift t) = Syn.shift (embedTerm t) :=
  embedTerm_subst (fun i => PTm.var i.succ) t

theorem embedTerm_up {n m : ℕ} (σ : Fin n → PTm m) :
    (fun i => embedTerm (Syn.up σ i)) = Syn.up (fun i => embedTerm (σ i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp [embedTerm_shift]

theorem embedFm_subst {n m : ℕ} (σ : Fin n → PTm m) (φ : Fm PTm n) :
    embedFm (φ.subst σ) = (embedFm φ).subst (fun i => embedTerm (σ i)) := by
  induction φ generalizing m with
  | eq s t => simp [embedFm, embedTerm_subst]
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp [embedFm, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [embedFm, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [embedFm, ih₁, ih₂]
  | all _ ih => simp [embedFm, ih, embedTerm_up]
  | ex _ ih => simp [embedFm, ih, embedTerm_up]

/-- Classical PRA in the constant-extended language `CTm`. -/
inductive CPRAExt : Theory CTm
  | pra {k : ℕ} {φ : Fm PTm k} (h : PRAAx k φ) : CPRAExt k (embedFm φ)
  | em {k : ℕ} (φ : Fm CTm k) : CPRAExt k (φ ⋎ (φ ⟶ Fm.bot))

/-- Erase every fresh constant `CTm.const c` to `PTm.zero`. -/
def eraseC {n : ℕ} : CTm n → PTm n
  | .var i => .var i
  | .const _ => PTm.zero
  | .app f ts => .app f (fun i => eraseC (ts i))

/-- Erase constants in a `Fm CTm n`. -/
def eraseCFm : {n : ℕ} → Fm CTm n → Fm PTm n
  | _, .eq s t => .eq (eraseC s) (eraseC t)
  | _, .bot => .bot
  | _, .and φ ψ => .and (eraseCFm φ) (eraseCFm ψ)
  | _, .or φ ψ => .or (eraseCFm φ) (eraseCFm ψ)
  | _, .imp φ ψ => .imp (eraseCFm φ) (eraseCFm ψ)
  | _, .all φ => .all (eraseCFm φ)
  | _, .ex φ => .ex (eraseCFm φ)

@[simp] theorem eraseC_var {n : ℕ} (i : Fin n) : eraseC (CTm.var i) = PTm.var i := rfl
@[simp] theorem eraseC_const {n : ℕ} (c : ℕ) : eraseC (CTm.const c : CTm n) = PTm.zero := rfl
@[simp] theorem eraseC_app {n k : ℕ} (f : PR k) (ts : Fin k → CTm n) :
    eraseC (CTm.app f ts) = PTm.app f (fun i => eraseC (ts i)) := rfl

theorem eraseC_subst {n m : ℕ} (σ : Fin n → CTm m) (t : CTm n) :
    eraseC (Syn.subst σ t) = Syn.subst (fun i => eraseC (σ i)) (eraseC t) := by
  induction t with
  | var _ => rfl
  | const _ => simp
  | app _ _ ih => simp [ih]

theorem eraseC_shift {n : ℕ} (t : CTm n) :
    eraseC (Syn.shift t) = Syn.shift (eraseC t) :=
  eraseC_subst (fun i => CTm.var i.succ) t

theorem eraseC_up {n m : ℕ} (σ : Fin n → CTm m) :
    (fun i => eraseC (Syn.up σ i)) = Syn.up (fun i => eraseC (σ i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp [eraseC_shift]

theorem eraseCFm_subst {n m : ℕ} (σ : Fin n → CTm m) (φ : Fm CTm n) :
    eraseCFm (φ.subst σ) = (eraseCFm φ).subst (fun i => eraseC (σ i)) := by
  induction φ generalizing m with
  | eq _ _ => simp [eraseCFm, eraseC_subst]
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp [eraseCFm, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [eraseCFm, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [eraseCFm, ih₁, ih₂]
  | all _ ih => simp [eraseCFm, ih, eraseC_up]
  | ex _ ih => simp [eraseCFm, ih, eraseC_up]

theorem eraseCFm_shift {n : ℕ} (φ : Fm CTm n) :
    eraseCFm φ.shift = (eraseCFm φ).shift :=
  eraseCFm_subst (fun i => CTm.var i.succ) φ

theorem map_shift_eraseCFm {n : ℕ} (Γ : List (Fm CTm n)) :
    (Γ.map Fm.shift).map eraseCFm = (Γ.map eraseCFm).map Fm.shift := by
  simp only [List.map_map]
  congr 1; funext χ; exact eraseCFm_shift χ

theorem eraseC_embedTerm {n : ℕ} (t : PTm n) : eraseC (embedTerm t) = t := by
  induction t with
  | var _ => rfl
  | app _ _ ih => simp [ih]

theorem eraseCFm_embedFm {n : ℕ} (φ : Fm PTm n) : eraseCFm (embedFm φ) = φ := by
  induction φ with
  | eq _ _ => simp [embedFm, eraseCFm, eraseC_embedTerm]
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp [embedFm, eraseCFm, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [embedFm, eraseCFm, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [embedFm, eraseCFm, ih₁, ih₂]
  | all _ ih => simp [embedFm, eraseCFm, ih]
  | ex _ ih => simp [embedFm, eraseCFm, ih]

theorem eraseC_inst {n : ℕ} (t : CTm n) :
    (fun i => eraseC (Syn.inst t i)) = Syn.inst (eraseC t) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem eraseC_prf {n : ℕ} {Γ : List (Fm CTm n)} {φ : Fm CTm n} (h : Γ ⊢[CPRAExt] φ) :
    Γ.map eraseCFm ⊢[CPRAAx] eraseCFm φ := by
  induction h with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | ax ha _ =>
    rw [eraseCFm_subst]
    cases ha with
    | pra hp =>
      rw [eraseCFm_embedFm]
      exact .ax (Or.inl hp) _
    | em ψ =>
      exact .ax (Or.inr ⟨eraseCFm ψ, rfl⟩) _
  | botE _ _ ih => exact .botE _ ih
  | andI _ _ ih₁ ih₂ => exact .andI ih₁ ih₂
  | andE₁ _ ih => exact .andE₁ ih
  | andE₂ _ ih => exact .andE₂ ih
  | orI₁ _ ih => exact .orI₁ ih
  | orI₂ _ ih => exact .orI₂ ih
  | orE _ _ _ ih ih₁ ih₂ => exact .orE ih ih₁ ih₂
  | impI _ ih => exact .impI ih
  | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
  | allI _ ih =>
    rw [map_shift_eraseCFm] at ih
    exact .allI ih
  | allE t _ ih =>
    rw [eraseCFm_subst, eraseC_inst]
    exact .allE (eraseC t) ih
  | exI t _ ih =>
    rw [eraseCFm_subst, eraseC_inst] at ih
    exact .exI (eraseC t) ih
  | exE _ _ ih₁ ih₂ =>
    simp only [List.map_cons, eraseCFm_shift, map_shift_eraseCFm] at ih₂
    exact .exE ih₁ ih₂
  | eqRefl t => exact .eqRefl (eraseC t)
  | eqSubst ψ _ _ _ _ ih₁ ih₂ =>
    rw [eraseCFm_subst] at ih₂ ⊢
    exact .eqSubst (eraseCFm ψ) _ _ ih₁ ih₂

/-- `CPRAExt` is a conservative extension of `CPRAAx`. -/
theorem cpraExt_conservative {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n}
    (h : Γ.map embedFm ⊢[CPRAExt] embedFm φ) : Γ ⊢[CPRAAx] φ := by
  have h1 := eraseC_prf h
  have hmap : (Γ.map embedFm).map eraseCFm = Γ := by
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id Γ]
    congr 1; funext χ; exact eraseCFm_embedFm χ
  rw [hmap, eraseCFm_embedFm] at h1
  exact h1

/-! ## Constant-bound measure and constant-to-variable replacement -/

/-- Maximum over a `Fin k`-indexed family of naturals. -/
def finMax : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finMax (fun i => f i.succ))

theorem le_finMax : {k : ℕ} → (f : Fin k → ℕ) → ∀ i : Fin k, f i ≤ finMax f
  | 0, _, i => i.elim0
  | _ + 1, f, i => Fin.cases (Nat.le_max_left _ _)
      (fun j => Nat.le_trans (le_finMax (fun l => f l.succ) j) (Nat.le_max_right _ _)) i

theorem finMax_le : {k : ℕ} → {f : Fin k → ℕ} → {c : ℕ} →
    (∀ i : Fin k, f i ≤ c) → finMax f ≤ c
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, g, _, h => Nat.max_le.2 ⟨h 0, finMax_le (f := fun j => g j.succ) (fun j => h j.succ)⟩

/-- Strict upper bound on constants occurring in a `CTm n`. -/
def maxConstTerm {n : ℕ} : CTm n → ℕ
  | .var _ => 0
  | .const c => c + 1
  | .app _ ts => finMax (fun i => maxConstTerm (ts i))

/-- Strict upper bound on constants occurring in a `Fm CTm n`. -/
def maxConstFm : {n : ℕ} → Fm CTm n → ℕ
  | _, .eq s t => max (maxConstTerm s) (maxConstTerm t)
  | _, .bot => 0
  | _, .and φ ψ => max (maxConstFm φ) (maxConstFm ψ)
  | _, .or φ ψ => max (maxConstFm φ) (maxConstFm ψ)
  | _, .imp φ ψ => max (maxConstFm φ) (maxConstFm ψ)
  | _, .all φ => maxConstFm φ
  | _, .ex φ => maxConstFm φ

theorem maxConstTerm_embedTerm {n : ℕ} : ∀ t : PTm n, maxConstTerm (embedTerm t) = 0
  | .var _ => rfl
  | .app _ ts =>
    Nat.eq_zero_of_le_zero (finMax_le (fun i => Nat.le_of_eq (maxConstTerm_embedTerm (ts i))))

theorem maxConstFm_embedFm : {n : ℕ} → (φ : Fm PTm n) → maxConstFm (embedFm φ) = 0
  | _, .eq s t => by simp [embedFm, maxConstFm, maxConstTerm_embedTerm]
  | _, .bot => rfl
  | _, .and φ ψ => by simp [embedFm, maxConstFm, maxConstFm_embedFm φ, maxConstFm_embedFm ψ]
  | _, .or φ ψ => by simp [embedFm, maxConstFm, maxConstFm_embedFm φ, maxConstFm_embedFm ψ]
  | _, .imp φ ψ => by simp [embedFm, maxConstFm, maxConstFm_embedFm φ, maxConstFm_embedFm ψ]
  | _, .all φ => maxConstFm_embedFm φ
  | _, .ex φ => maxConstFm_embedFm φ

theorem maxConstTerm_subst {n m B : ℕ} {σ : Fin n → CTm m}
    (hσ : ∀ i, maxConstTerm (σ i) ≤ B) :
    ∀ t : CTm n, maxConstTerm t ≤ B → maxConstTerm (Syn.subst σ t) ≤ B
  | .var i, _ => hσ i
  | .const _, h => h
  | .app _ ts, h => finMax_le fun i =>
    maxConstTerm_subst hσ (ts i) (Nat.le_trans (le_finMax (fun j => maxConstTerm (ts j)) i) h)

theorem maxConstFm_subst {n m B : ℕ} {σ : Fin n → CTm m}
    (hσ : ∀ i, maxConstTerm (σ i) ≤ B) :
    ∀ φ : Fm CTm n, maxConstFm φ ≤ B → maxConstFm (φ.subst σ) ≤ B
  | .eq s t, h => by
    simp only [Fm.subst_eq, maxConstFm, Nat.max_le] at h ⊢
    exact ⟨maxConstTerm_subst hσ s h.1, maxConstTerm_subst hσ t h.2⟩
  | .bot, _ => Nat.zero_le _
  | .and φ ψ, h => by
    simp only [Fm.subst_and, maxConstFm, Nat.max_le] at h ⊢
    exact ⟨maxConstFm_subst hσ φ h.1, maxConstFm_subst hσ ψ h.2⟩
  | .or φ ψ, h => by
    simp only [Fm.subst_or, maxConstFm, Nat.max_le] at h ⊢
    exact ⟨maxConstFm_subst hσ φ h.1, maxConstFm_subst hσ ψ h.2⟩
  | .imp φ ψ, h => by
    simp only [Fm.subst_imp, maxConstFm, Nat.max_le] at h ⊢
    exact ⟨maxConstFm_subst hσ φ h.1, maxConstFm_subst hσ ψ h.2⟩
  | .all φ, h => by
    apply maxConstFm_subst _ φ h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.zero_le _
    · exact maxConstTerm_subst (fun _ => Nat.zero_le _) _ (hσ j)
  | .ex φ, h => by
    apply maxConstFm_subst _ φ h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.zero_le _
    · exact maxConstTerm_subst (fun _ => Nat.zero_le _) _ (hσ j)

/-- Weakening an `n`-ary context to `(n + 1)`-ary by appending an unused outermost variable. -/
def weakenTail {n : ℕ} : Fin n → CTm (n + 1) := fun i => .var i.castSucc

theorem up_weakenTail (n : ℕ) : Syn.up (weakenTail (n := n)) = weakenTail := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [weakenTail, Fin.castSucc_succ]

/-- Replace constant `c` by the outermost fresh free variable `Fin.last n`. -/
def replaceConst (c : ℕ) {n : ℕ} : CTm n → CTm (n + 1)
  | .var i => .var i.castSucc
  | .const d => if d = c then .var (Fin.last n) else .const d
  | .app f ts => .app f (fun i => replaceConst c (ts i))

/-- Formula version of `replaceConst`. -/
def replaceConstFm (c : ℕ) : {n : ℕ} → Fm CTm n → Fm CTm (n + 1)
  | _, .eq s t => .eq (replaceConst c s) (replaceConst c t)
  | _, .bot => .bot
  | _, .and φ ψ => .and (replaceConstFm c φ) (replaceConstFm c ψ)
  | _, .or φ ψ => .or (replaceConstFm c φ) (replaceConstFm c ψ)
  | _, .imp φ ψ => .imp (replaceConstFm c φ) (replaceConstFm c ψ)
  | _, .all φ => .all (replaceConstFm c φ)
  | _, .ex φ => .ex (replaceConstFm c φ)

@[simp] theorem replaceConst_var (c : ℕ) {n : ℕ} (i : Fin n) :
    replaceConst c (Syn.var i : CTm n) = Syn.var i.castSucc := rfl

@[simp] theorem replaceConst_app (c : ℕ) {n k : ℕ} (f : PR k) (ts : Fin k → CTm n) :
    replaceConst c (CTm.app f ts) = CTm.app f (fun i => replaceConst c (ts i)) := rfl

/-- Lift a substitution past the fresh variable `Fin.last`. -/
def liftSub (c : ℕ) {n m : ℕ} (σ : Fin n → CTm m) : Fin (n + 1) → CTm (m + 1) :=
  Fin.lastCases (.var (Fin.last m)) (fun i => replaceConst c (σ i))

theorem replaceConst_subst (c : ℕ) {n m : ℕ} (σ : Fin n → CTm m) (t : CTm n) :
    replaceConst c (Syn.subst σ t) = Syn.subst (liftSub c σ) (replaceConst c t) := by
  induction t with
  | var i => simp [liftSub]
  | const d =>
    dsimp [replaceConst]
    split
    · simp [liftSub]
    · simp
  | app _ _ ih => simp [ih]

theorem replaceConst_shift (c : ℕ) {n : ℕ} (t : CTm n) :
    replaceConst c (Syn.shift t) = Syn.shift (replaceConst c t) := by
  rw [Syn.shift, replaceConst_subst, Syn.shift]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftSub, Fin.succ_last]
  · simp [liftSub, Fin.castSucc_succ]

theorem liftSub_up (c : ℕ) {n m : ℕ} (σ : Fin n → CTm m) :
    liftSub c (Syn.up σ) = Syn.up (liftSub c σ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · dsimp only [liftSub]
    rw [Fin.lastCases_last, ← Fin.succ_last (n := n), Syn.up, Fin.cases_succ, liftSub, Fin.lastCases_last]
    change CTm.var (Fin.last (m + 1)) = CTm.var (Fin.last m).succ
    rw [Fin.succ_last]
  · refine Fin.cases ?_ (fun l => ?_) j
    · dsimp only [liftSub]
      rw [Fin.lastCases_castSucc, Fin.castSucc_zero]
      simp [Syn.up, Fin.castSucc_zero]
    · dsimp only [liftSub]
      rw [Fin.lastCases_castSucc, Fin.castSucc_succ, Syn.up, Fin.cases_succ, Syn.up, Fin.cases_succ,
        replaceConst_shift, liftSub, Fin.lastCases_castSucc]

theorem replaceConstFm_subst (c : ℕ) {n m : ℕ} (σ : Fin n → CTm m) (φ : Fm CTm n) :
    replaceConstFm c (φ.subst σ) = (replaceConstFm c φ).subst (liftSub c σ) := by
  induction φ generalizing m with
  | eq _ _ => simp [replaceConstFm, replaceConst_subst]
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp [replaceConstFm, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [replaceConstFm, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [replaceConstFm, ih₁, ih₂]
  | all _ ih => simp [replaceConstFm, ih, liftSub_up]
  | ex _ ih => simp [replaceConstFm, ih, liftSub_up]

theorem replaceConstFm_shift (c : ℕ) {n : ℕ} (φ : Fm CTm n) :
    replaceConstFm c φ.shift = (replaceConstFm c φ).shift := by
  rw [Fm.shift, replaceConstFm_subst, Fm.shift]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftSub, Fin.succ_last]
  · simp [liftSub, Fin.castSucc_succ]

theorem map_shift_replaceConstFm (c : ℕ) {n : ℕ} (Γ : List (Fm CTm n)) :
    (Γ.map Fm.shift).map (replaceConstFm c) = (Γ.map (replaceConstFm c)).map Fm.shift := by
  simp only [List.map_map]
  congr 1; funext χ; exact replaceConstFm_shift c χ

theorem liftSub_inst (c : ℕ) {n : ℕ} (t : CTm n) :
    liftSub c (Syn.inst t) = Syn.inst (replaceConst c t) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · dsimp only [liftSub]
    rw [Fin.lastCases_last, ← Fin.succ_last, Syn.inst, Fin.cases_succ]
    rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · dsimp only [liftSub]
      rw [Fin.lastCases_castSucc, Fin.castSucc_zero]
      rfl
    · dsimp only [liftSub]
      rw [Fin.lastCases_castSucc, Fin.castSucc_succ, Syn.inst, Fin.cases_succ, Syn.inst, Fin.cases_succ]
      rfl

theorem replaceConst_of_le {c n : ℕ} {t : CTm n} (h : maxConstTerm t ≤ c) :
    replaceConst c t = Syn.subst weakenTail t := by
  induction t with
  | var _ => rfl
  | const d =>
    have hne : d ≠ c := Nat.ne_of_lt (Nat.lt_of_succ_le h)
    simp [replaceConst, hne]
  | app f ts ih =>
    simp only [replaceConst_app, CTm.subst_app]
    congr 1; funext i
    exact ih i (Nat.le_trans (le_finMax (fun j => maxConstTerm (ts j)) i) h)

theorem replaceConstFm_of_le {c n : ℕ} {φ : Fm CTm n} (h : maxConstFm φ ≤ c) :
    replaceConstFm c φ = φ.subst weakenTail := by
  induction φ with
  | eq s t =>
    simp only [maxConstFm, Nat.max_le] at h
    simp [replaceConstFm, replaceConst_of_le h.1, replaceConst_of_le h.2]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [maxConstFm, Nat.max_le] at h
    simp [replaceConstFm, ih₁ h.1, ih₂ h.2]
  | or _ _ ih₁ ih₂ =>
    simp only [maxConstFm, Nat.max_le] at h
    simp [replaceConstFm, ih₁ h.1, ih₂ h.2]
  | imp _ _ ih₁ ih₂ =>
    simp only [maxConstFm, Nat.max_le] at h
    simp [replaceConstFm, ih₁ h.1, ih₂ h.2]
  | all _ ih =>
    simp only [replaceConstFm, Fm.subst_all, up_weakenTail]
    exact congrArg Fm.all (ih h)
  | ex _ ih =>
    simp only [replaceConstFm, Fm.subst_ex, up_weakenTail]
    exact congrArg Fm.ex (ih h)

theorem replaceConstFm_zero_of_le {c : ℕ} {ψ : Fm CTm 0} (h : maxConstFm ψ ≤ c) :
    replaceConstFm c ψ = ψ.shift := by
  rw [replaceConstFm_of_le h, Fm.shift]
  congr 1; funext i; exact i.elim0

theorem replaceConstFm_inst_of_le {c : ℕ} {φ : Fm CTm 1} (h : maxConstFm φ ≤ c) :
    replaceConstFm c (φ.subst (Syn.inst (CTm.const c))) = φ := by
  rw [replaceConstFm_subst, replaceConstFm_of_le h, Fm.subst_subst]
  have e : (fun i : Fin 1 => Syn.subst (liftSub c (Syn.inst (CTm.const c))) (weakenTail i)) = Syn.var := by
    funext i
    fin_cases i
    change Syn.subst (liftSub c (Syn.inst (CTm.const c))) (Syn.var (0 : Fin 1).castSucc) = Syn.var 0
    rw [Syn.subst_var, liftSub, Fin.lastCases_castSucc, Syn.inst, Fin.cases_zero]
    simp [replaceConst]
  rw [e, Fm.subst_id]

theorem replaceConst_prf (c : ℕ) {n : ℕ} {Γ : List (Fm CTm n)} {φ : Fm CTm n}
    (h : Γ ⊢[CPRAExt] φ) :
    Γ.map (replaceConstFm c) ⊢[CPRAExt] replaceConstFm c φ := by
  induction h with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | ax ha _ =>
    rw [replaceConstFm_subst]
    cases ha with
    | @pra k ψ hp =>
      rw [replaceConstFm_of_le (by rw [maxConstFm_embedFm]; exact Nat.zero_le c), Fm.subst_subst]
      exact .ax (.pra hp) _
    | em ψ =>
      exact .ax (.em (replaceConstFm c ψ)) _
  | botE _ _ ih => exact .botE _ ih
  | andI _ _ ih₁ ih₂ => exact .andI ih₁ ih₂
  | andE₁ _ ih => exact .andE₁ ih
  | andE₂ _ ih => exact .andE₂ ih
  | orI₁ _ ih => exact .orI₁ ih
  | orI₂ _ ih => exact .orI₂ ih
  | orE _ _ _ ih ih₁ ih₂ => exact .orE ih ih₁ ih₂
  | impI _ ih => exact .impI ih
  | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
  | allI _ ih =>
    rw [map_shift_replaceConstFm] at ih
    exact .allI ih
  | allE t _ ih =>
    rw [replaceConstFm_subst, liftSub_inst]
    exact .allE (replaceConst c t) ih
  | exI t _ ih =>
    rw [replaceConstFm_subst, liftSub_inst] at ih
    exact .exI (replaceConst c t) ih
  | exE _ _ ih₁ ih₂ =>
    simp only [List.map_cons, replaceConstFm_shift, map_shift_replaceConstFm] at ih₂
    exact .exE ih₁ ih₂
  | eqRefl t => exact .eqRefl (replaceConst c t)
  | eqSubst ψ σ σ' _ _ ih₁ ih₂ =>
    rw [replaceConstFm_subst] at ih₂ ⊢
    refine .eqSubst (replaceConstFm c ψ) (liftSub c σ) (liftSub c σ') ?_ ih₂
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [liftSub] using Prf.eqRefl (CTm.var (Fin.last _))
    · simpa [liftSub, replaceConstFm] using ih₁ j

/-- Consistency and finite usage in `CPRAExt`. -/
def UsesC {n : ℕ} (S : Set (Fm CTm n)) (Δ : List (Fm CTm n)) : Prop :=
  ∀ a ∈ Δ, a ∈ S

def ConsistentC (S : Set (Fm CTm 0)) : Prop :=
  ∀ {Δ}, UsesC S Δ → ¬ (Δ ⊢[CPRAExt] Fm.bot)

theorem consistent_add_henkin {T : Set (Fm CTm 0)} {c : ℕ} {φ : Fm CTm 1}
    (hCons : ConsistentC T) (hT : ∀ ψ ∈ T, maxConstFm ψ ≤ c) (hφ : maxConstFm φ ≤ c) :
    ConsistentC (insert (Fm.ex φ ⟶ φ.subst (Syn.inst (CTm.const c))) T) := by
  classical
  intro Δ hUses hBot
  let henk : Fm CTm 0 := Fm.ex φ ⟶ φ.subst (Syn.inst (CTm.const c))
  let Δ' := Δ.filter (· ≠ henk)
  have hUses' : UsesC T Δ' := by
    intro a ha
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp ha
    exact (Set.mem_insert_iff.mp (hUses a hmem)).resolve_left (of_decide_eq_true hne)
  have hSub : Δ ⊆ henk :: Δ' := by
    intro a ha
    by_cases e : a = henk
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, decide_eq_true e⟩)
  have hBot' : henk :: Δ' ⊢[CPRAExt] Fm.bot := hBot.weaken hSub
  have hShift0 := replaceConst_prf c hBot'
  have hExEq : replaceConstFm c (Fm.ex φ) = (Fm.ex φ).shift :=
    replaceConstFm_zero_of_le (ψ := Fm.ex φ) hφ
  have hHenkEq : replaceConstFm c henk = ((Fm.ex φ).shift ⟶ φ) := by
    change (replaceConstFm c (Fm.ex φ) ⟶ replaceConstFm c (φ.subst (Syn.inst (CTm.const c)))) = _
    rw [hExEq, replaceConstFm_inst_of_le hφ]
  have hMapEq : Δ'.map (replaceConstFm c) = Δ'.map Fm.shift :=
    List.map_congr_left fun ψ hψ => replaceConstFm_zero_of_le (hT ψ (hUses' ψ hψ))
  have hShift : (((Fm.ex φ).shift ⟶ φ) :: Δ'.map Fm.shift) ⊢[CPRAExt] Fm.bot := by
    rw [List.map_cons, hHenkEq, hMapEq] at hShift0
    exact hShift0
  have hCase1 : (Fm.ex φ :: Δ') ⊢[CPRAExt] Fm.bot := by
    refine .exE Prf.hyp0 (hShift.trans ?_)
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | htail
    · exact .impI Prf.hyp1
    · rw [List.map_cons]
      exact .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail))
  have hCase2 : ((Fm.ex φ ⟶ Fm.bot) :: Δ') ⊢[CPRAExt] Fm.bot := by
    let cZero : CTm 0 := .app PR.zero Fin.elim0
    have hInst := hShift.subst (Syn.inst cZero)
    have hImpEq : ((Fm.ex φ).shift ⟶ φ).subst (Syn.inst cZero) =
        (Fm.ex φ ⟶ φ.subst (Syn.inst cZero)) := by
      simp [Fm.subst_imp, Fm.subst_shift, Fm.subst_id]
    have hMapBack : (Δ'.map Fm.shift).map (fun χ => χ.subst (Syn.inst cZero)) = Δ' := by
      simp only [List.map_map]
      conv_rhs => rw [← List.map_id Δ']
      congr 1; funext χ
      simp [Fm.subst_shift, Fm.subst_id]
    rw [List.map_cons, hImpEq, hMapBack] at hInst
    refine hInst.trans ?_
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | htail
    · exact .impI (.botE _ (.impE Prf.hyp1 Prf.hyp0))
    · exact .hyp (List.mem_cons_of_mem _ htail)
  exact hCons hUses' (.orE (.axm (.em (Fm.ex φ))) hCase1 hCase2)

/-! ## Countability of symbols, extended terms, and extended formulas -/

/-- Structural depth of a primitive-recursive symbol. -/
def prDepth : {k : ℕ} → PR k → ℕ
  | _, .zero => 0
  | _, .succ => 0
  | _, .proj _ => 0
  | _, .comp f gs => max (prDepth f) (finMax (fun j => prDepth (gs j))) + 1
  | _, .prec f g => max (prDepth f) (prDepth g) + 1

abbrev PRLevel (d : ℕ) := { p : Σ k : ℕ, PR k // prDepth p.2 ≤ d }

instance prLevelCountable : ∀ d : ℕ, Countable (PRLevel d)
  | 0 => by
    let T := Unit ⊕ Unit ⊕ Σ k : ℕ, Fin k
    let emb : PRLevel 0 → T := fun ⟨⟨k, p⟩, hp⟩ =>
      match p, hp with
      | .zero, _ => .inl ()
      | .succ, _ => .inr (.inl ())
      | .proj i, _ => .inr (.inr ⟨k, i⟩)
      | .comp _ _, hp => False.elim (Nat.not_succ_le_zero _ hp)
      | .prec _ _, hp => False.elim (Nat.not_succ_le_zero _ hp)
    let dec : T → Option (Σ k : ℕ, PR k)
      | .inl () => some ⟨0, .zero⟩
      | .inr (.inl ()) => some ⟨1, .succ⟩
      | .inr (.inr ⟨k, i⟩) => some ⟨k, .proj i⟩
    refine Function.Injective.countable (f := emb) fun x y heq => by
      have hx : dec (emb x) = some x.1 := by
        rcases x with ⟨⟨k, p⟩, hp⟩
        cases p with
        | zero => rfl
        | succ => rfl
        | proj _ => rfl
        | comp => exact False.elim (Nat.not_succ_le_zero _ hp)
        | prec => exact False.elim (Nat.not_succ_le_zero _ hp)
      have hy : dec (emb y) = some y.1 := by
        rcases y with ⟨⟨k, p⟩, hp⟩
        cases p with
        | zero => rfl
        | succ => rfl
        | proj _ => rfl
        | comp => exact False.elim (Nat.not_succ_le_zero _ hp)
        | prec => exact False.elim (Nat.not_succ_le_zero _ hp)
      rw [← heq] at hy
      exact Subtype.ext (Option.some.inj (hx.symm.trans hy))
  | d + 1 => by
    letI : Countable (PRLevel d) := prLevelCountable d
    letI : ∀ m : ℕ, Countable { p : PR m // prDepth p ≤ d } := fun m =>
      Function.Injective.countable
        (f := fun x : { p : PR m // prDepth p ≤ d } => (⟨⟨m, x.1⟩, x.2⟩ : PRLevel d))
        (by
          rintro ⟨a, _⟩ ⟨b, _⟩ h
          have h1 : (⟨m, a⟩ : Σ k' : ℕ, PR k') = ⟨m, b⟩ := congrArg Subtype.val h
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj h1).2))
    let T :=
      Unit ⊕ Unit ⊕ (Σ k : ℕ, Fin k) ⊕
      (Σ m : ℕ, Σ k : ℕ, { f : PR m // prDepth f ≤ d } × (Fin m → { g : PR k // prDepth g ≤ d })) ⊕
      (Σ k : ℕ, { f : PR k // prDepth f ≤ d } × { g : PR (k + 2) // prDepth g ≤ d })
    let emb : PRLevel (d + 1) → T := fun ⟨⟨k, p⟩, hp⟩ =>
      match p, hp with
      | .zero, _ => .inl ()
      | .succ, _ => .inr (.inl ())
      | .proj i, _ => .inr (.inr (.inl ⟨k, i⟩))
      | @PR.comp m k f gs, hp =>
        have hle : max (prDepth f) (finMax (fun j => prDepth (gs j))) ≤ d := Nat.le_of_succ_le_succ hp
        .inr (.inr (.inr (.inl ⟨m, k,
          ⟨f, Nat.le_trans (Nat.le_max_left _ _) hle⟩,
          fun j => ⟨gs j, Nat.le_trans (le_finMax (fun l => prDepth (gs l)) j) (Nat.le_trans (Nat.le_max_right _ _) hle)⟩⟩)))
      | @PR.prec k f g, hp =>
        have hle : max (prDepth f) (prDepth g) ≤ d := Nat.le_of_succ_le_succ hp
        .inr (.inr (.inr (.inr ⟨k,
          ⟨f, Nat.le_trans (Nat.le_max_left _ _) hle⟩,
          ⟨g, Nat.le_trans (Nat.le_max_right _ _) hle⟩⟩)))
    let dec : T → Σ k : ℕ, PR k
      | .inl () => ⟨0, .zero⟩
      | .inr (.inl ()) => ⟨1, .succ⟩
      | .inr (.inr (.inl ⟨k, i⟩)) => ⟨k, .proj i⟩
      | .inr (.inr (.inr (.inl ⟨_, k, f, gs⟩))) => ⟨k, .comp f.1 (fun j => (gs j).1)⟩
      | .inr (.inr (.inr (.inr ⟨k, f, g⟩))) => ⟨k + 1, .prec f.1 g.1⟩
    refine Function.Injective.countable (f := emb) fun x y heq => by
      have hx : dec (emb x) = x.1 := by rcases x with ⟨⟨k, p⟩, hp⟩; cases p <;> rfl
      have hy : dec (emb y) = y.1 := by rcases y with ⟨⟨k, p⟩, hp⟩; cases p <;> rfl
      rw [← heq] at hy
      exact Subtype.ext (hx.symm.trans hy)

instance prCountable (k : ℕ) : Countable (PR k) :=
  Function.Injective.countable
    (f := fun p : PR k => (⟨prDepth p, ⟨⟨k, p⟩, Nat.le_refl _⟩⟩ : Σ d, PRLevel d))
    (fun a b h => by
      have h1 : (⟨k, a⟩ : Σ k' : ℕ, PR k') = ⟨k, b⟩ :=
        congrArg (fun z : Σ d, PRLevel d => z.2.1) h
      exact eq_of_heq (Sigma.mk.inj h1).2)

/-- Structural depth of a `CTm n`. -/
def ctmDepth {n : ℕ} : CTm n → ℕ
  | .var _ => 0
  | .const _ => 0
  | .app _ ts => finMax (fun i => ctmDepth (ts i)) + 1

abbrev CTmLevel (n d : ℕ) := { t : CTm n // ctmDepth t ≤ d }

instance ctmLevelCountable (n : ℕ) : ∀ d : ℕ, Countable (CTmLevel n d)
  | 0 => by
    let emb : CTmLevel n 0 → Fin n ⊕ ℕ := fun ⟨t, ht⟩ =>
      match t, ht with
      | .var i, _ => .inl i
      | .const c, _ => .inr c
      | .app _ _, ht => False.elim (Nat.not_succ_le_zero _ ht)
    let dec : Fin n ⊕ ℕ → CTm n
      | .inl i => .var i
      | .inr c => .const c
    refine Function.Injective.countable (f := emb) fun x y heq => by
      have hx : dec (emb x) = x.1 := by
        rcases x with ⟨t, ht⟩
        cases t with
        | var => rfl
        | const => rfl
        | app => exact False.elim (Nat.not_succ_le_zero _ ht)
      have hy : dec (emb y) = y.1 := by
        rcases y with ⟨t, ht⟩
        cases t with
        | var => rfl
        | const => rfl
        | app => exact False.elim (Nat.not_succ_le_zero _ ht)
      rw [← heq] at hy
      exact Subtype.ext (hx.symm.trans hy)
  | d + 1 => by
    letI : Countable (CTmLevel n d) := ctmLevelCountable n d
    let T := Fin n ⊕ ℕ ⊕ (Σ k : ℕ, PR k × (Fin k → CTmLevel n d))
    let emb : CTmLevel n (d + 1) → T := fun ⟨t, ht⟩ =>
      match t, ht with
      | .var i, _ => .inl i
      | .const c, _ => .inr (.inl c)
      | @CTm.app _ k f ts, ht =>
        have hle := Nat.le_of_succ_le_succ ht
        .inr (.inr ⟨k, f, fun i => ⟨ts i, Nat.le_trans (le_finMax (fun j => ctmDepth (ts j)) i) hle⟩⟩)
    let dec : T → CTm n
      | .inl i => .var i
      | .inr (.inl c) => .const c
      | .inr (.inr ⟨_, f, ts⟩) => .app f (fun i => (ts i).1)
    refine Function.Injective.countable (f := emb) fun x y heq => by
      have hx : dec (emb x) = x.1 := by rcases x with ⟨t, ht⟩; cases t <;> rfl
      have hy : dec (emb y) = y.1 := by rcases y with ⟨t, ht⟩; cases t <;> rfl
      rw [← heq] at hy
      exact Subtype.ext (hx.symm.trans hy)

instance ctmCountable (n : ℕ) : Countable (CTm n) :=
  Function.Injective.countable
    (f := fun t : CTm n => (⟨ctmDepth t, ⟨t, Nat.le_refl _⟩⟩ : Σ d, CTmLevel n d))
    (fun _ _ h => congrArg (fun z : Σ d, CTmLevel n d => z.2.1) h)

/-- Structural depth of a `Fm CTm n`. -/
def fmDepth : {n : ℕ} → Fm CTm n → ℕ
  | _, .eq _ _ => 0
  | _, .bot => 0
  | _, .and φ ψ => max (fmDepth φ) (fmDepth ψ) + 1
  | _, .or φ ψ => max (fmDepth φ) (fmDepth ψ) + 1
  | _, .imp φ ψ => max (fmDepth φ) (fmDepth ψ) + 1
  | _, .all φ => fmDepth φ + 1
  | _, .ex φ => fmDepth φ + 1

abbrev FmLevel (d : ℕ) := { p : Σ n : ℕ, Fm CTm n // fmDepth p.2 ≤ d }

instance fmLevelCountable : ∀ d : ℕ, Countable (FmLevel d)
  | 0 => by
    let T := (Σ n : ℕ, CTm n × CTm n) ⊕ ℕ
    let emb : FmLevel 0 → T := fun ⟨⟨n, φ⟩, hφ⟩ =>
      match φ, hφ with
      | .eq s t, _ => .inl ⟨n, s, t⟩
      | .bot, _ => .inr n
      | .and _ _, h => False.elim (Nat.not_succ_le_zero _ h)
      | .or _ _, h => False.elim (Nat.not_succ_le_zero _ h)
      | .imp _ _, h => False.elim (Nat.not_succ_le_zero _ h)
      | .all _, h => False.elim (Nat.not_succ_le_zero _ h)
      | .ex _, h => False.elim (Nat.not_succ_le_zero _ h)
    let dec : T → Σ n : ℕ, Fm CTm n
      | .inl ⟨n, s, t⟩ => ⟨n, .eq s t⟩
      | .inr n => ⟨n, .bot⟩
    refine Function.Injective.countable (f := emb) fun x y heq => by
      have hx : dec (emb x) = x.1 := by
        rcases x with ⟨⟨n, φ⟩, hφ⟩
        cases φ with
        | eq => rfl
        | bot => rfl
        | and => exact False.elim (Nat.not_succ_le_zero _ hφ)
        | or => exact False.elim (Nat.not_succ_le_zero _ hφ)
        | imp => exact False.elim (Nat.not_succ_le_zero _ hφ)
        | all => exact False.elim (Nat.not_succ_le_zero _ hφ)
        | ex => exact False.elim (Nat.not_succ_le_zero _ hφ)
      have hy : dec (emb y) = y.1 := by
        rcases y with ⟨⟨n, φ⟩, hφ⟩
        cases φ with
        | eq => rfl
        | bot => rfl
        | and => exact False.elim (Nat.not_succ_le_zero _ hφ)
        | or => exact False.elim (Nat.not_succ_le_zero _ hφ)
        | imp => exact False.elim (Nat.not_succ_le_zero _ hφ)
        | all => exact False.elim (Nat.not_succ_le_zero _ hφ)
        | ex => exact False.elim (Nat.not_succ_le_zero _ hφ)
      rw [← heq] at hy
      exact Subtype.ext (hx.symm.trans hy)
  | d + 1 => by
    letI : Countable (FmLevel d) := fmLevelCountable d
    letI : ∀ n : ℕ, Countable { φ : Fm CTm n // fmDepth φ ≤ d } := fun n =>
      Function.Injective.countable
        (f := fun x : { φ : Fm CTm n // fmDepth φ ≤ d } => (⟨⟨n, x.1⟩, x.2⟩ : FmLevel d))
        (by rintro ⟨a, _⟩ ⟨b, _⟩ h; cases h; rfl)
    let T :=
      (Σ n : ℕ, CTm n × CTm n) ⊕ ℕ ⊕
      (Σ n : ℕ, Fin 3 × { φ : Fm CTm n // fmDepth φ ≤ d } × { ψ : Fm CTm n // fmDepth ψ ≤ d }) ⊕
      (Σ n : ℕ, Bool × { φ : Fm CTm (n + 1) // fmDepth φ ≤ d })
    let emb : FmLevel (d + 1) → T := fun ⟨⟨n, φ⟩, hφ⟩ =>
      match φ, hφ with
      | .eq s t, _ => .inl ⟨n, s, t⟩
      | .bot, _ => .inr (.inl n)
      | .and φ ψ, h =>
        have hle := Nat.le_of_succ_le_succ h
        .inr (.inr (.inl ⟨n, 0, ⟨φ, Nat.le_trans (Nat.le_max_left _ _) hle⟩,
          ⟨ψ, Nat.le_trans (Nat.le_max_right _ _) hle⟩⟩))
      | .or φ ψ, h =>
        have hle := Nat.le_of_succ_le_succ h
        .inr (.inr (.inl ⟨n, 1, ⟨φ, Nat.le_trans (Nat.le_max_left _ _) hle⟩,
          ⟨ψ, Nat.le_trans (Nat.le_max_right _ _) hle⟩⟩))
      | .imp φ ψ, h =>
        have hle := Nat.le_of_succ_le_succ h
        .inr (.inr (.inl ⟨n, 2, ⟨φ, Nat.le_trans (Nat.le_max_left _ _) hle⟩,
          ⟨ψ, Nat.le_trans (Nat.le_max_right _ _) hle⟩⟩))
      | .all φ, h =>
        .inr (.inr (.inr ⟨n, false, ⟨φ, Nat.le_of_succ_le_succ h⟩⟩))
      | .ex φ, h =>
        .inr (.inr (.inr ⟨n, true, ⟨φ, Nat.le_of_succ_le_succ h⟩⟩))
    let dec : T → Σ n : ℕ, Fm CTm n
      | .inl ⟨n, s, t⟩ => ⟨n, .eq s t⟩
      | .inr (.inl n) => ⟨n, .bot⟩
      | .inr (.inr (.inl ⟨n, 0, φ, ψ⟩)) => ⟨n, .and φ.1 ψ.1⟩
      | .inr (.inr (.inl ⟨n, 1, φ, ψ⟩)) => ⟨n, .or φ.1 ψ.1⟩
      | .inr (.inr (.inl ⟨n, 2, φ, ψ⟩)) => ⟨n, .imp φ.1 ψ.1⟩
      | .inr (.inr (.inr ⟨n, false, φ⟩)) => ⟨n, .all φ.1⟩
      | .inr (.inr (.inr ⟨n, true, φ⟩)) => ⟨n, .ex φ.1⟩
    refine Function.Injective.countable (f := emb) fun x y heq => by
      have hx : dec (emb x) = x.1 := by rcases x with ⟨⟨n, φ⟩, hφ⟩; cases φ <;> rfl
      have hy : dec (emb y) = y.1 := by rcases y with ⟨⟨n, φ⟩, hφ⟩; cases φ <;> rfl
      rw [← heq] at hy
      exact Subtype.ext (hx.symm.trans hy)

instance fmCountable (n : ℕ) : Countable (Fm CTm n) :=
  Function.Injective.countable
    (f := fun φ : Fm CTm n => (⟨fmDepth φ, ⟨⟨n, φ⟩, Nat.le_refl _⟩⟩ : Σ d, FmLevel d))
    (fun a b h => by
      have h1 : (⟨n, a⟩ : Σ m : ℕ, Fm CTm m) = ⟨n, b⟩ :=
        congrArg (fun z : Σ d, FmLevel d => z.2.1) h
      exact eq_of_heq (Sigma.mk.inj h1).2)

/-! ## Henkin chain, Zorn maximal consistent extension, and quotient model -/

/-- Recursive Henkin completion stages `(T_k, bound_k)`. -/
noncomputable def henkinChain (T₀ : Set (Fm CTm 0)) (enum : ℕ → Fm CTm 1) :
    ℕ → Set (Fm CTm 0) × ℕ
  | 0 => (T₀, 0)
  | k + 1 =>
    let st := henkinChain T₀ enum k
    let ck := max st.2 (maxConstFm (enum k))
    (insert (Fm.ex (enum k) ⟶ (enum k).subst (Syn.inst (CTm.const ck))) st.1, ck + 1)

theorem henkinChain_mono (T₀ : Set (Fm CTm 0)) (enum : ℕ → Fm CTm 1) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (henkinChain T₀ enum k₁).1 ⊆ (henkinChain T₀ enum k₂).1
  | _, _, h => by
    induction h with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans ih (Set.subset_insert _ _)

theorem henkinChain_bound (T₀ : Set (Fm CTm 0)) (hT₀ : ∀ ψ ∈ T₀, maxConstFm ψ = 0)
    (enum : ℕ → Fm CTm 1) (k : ℕ) :
    ∀ ψ ∈ (henkinChain T₀ enum k).1, maxConstFm ψ ≤ (henkinChain T₀ enum k).2 := by
  induction k with
  | zero =>
    intro ψ hψ
    exact Nat.le_of_eq (hT₀ ψ hψ)
  | succ k ih =>
    intro ψ hψ
    dsimp [henkinChain] at hψ ⊢
    set st := henkinChain T₀ enum k
    set ck := max st.2 (maxConstFm (enum k))
    rcases Set.mem_insert_iff.mp hψ with rfl | htail
    · simp only [maxConstFm, Nat.max_le]
      refine ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _), ?_⟩
      apply maxConstFm_subst _ _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
      intro i
      fin_cases i
      exact Nat.le_refl (ck + 1)
    · exact Nat.le_trans (ih ψ htail) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _))

theorem henkinChain_consistent (T₀ : Set (Fm CTm 0)) (hCons : ConsistentC T₀)
    (hT₀ : ∀ ψ ∈ T₀, maxConstFm ψ = 0) (enum : ℕ → Fm CTm 1) (k : ℕ) :
    ConsistentC (henkinChain T₀ enum k).1 := by
  induction k with
  | zero => exact hCons
  | succ k ih =>
    dsimp [henkinChain]
    set st := henkinChain T₀ enum k
    set ck := max st.2 (maxConstFm (enum k))
    have hb : ∀ ψ ∈ st.1, maxConstFm ψ ≤ ck := fun ψ hψ =>
      Nat.le_trans (henkinChain_bound T₀ hT₀ enum k ψ hψ) (Nat.le_max_left _ _)
    change ConsistentC (insert (Fm.ex (enum k) ⟶ (enum k).subst (Syn.inst (CTm.const ck))) st.1)
    exact consistent_add_henkin (T := st.1) (c := ck) (φ := enum k) ih hb
      (Nat.le_max_right st.2 (maxConstFm (enum k)))

theorem henkinChain_union_consistent (T₀ : Set (Fm CTm 0)) (hCons : ConsistentC T₀)
    (hT₀ : ∀ ψ ∈ T₀, maxConstFm ψ = 0) (enum : ℕ → Fm CTm 1) :
    ConsistentC (⋃ k : ℕ, (henkinChain T₀ enum k).1) := by
  have exists_stage : ∀ Δ : List (Fm CTm 0), UsesC (⋃ k, (henkinChain T₀ enum k).1) Δ →
      ∃ K : ℕ, UsesC (henkinChain T₀ enum K).1 Δ := by
    intro Δ hUses
    induction Δ with
    | nil => exact ⟨0, by simp [UsesC]⟩
    | cons a Δ ih =>
      obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (hUses a List.mem_cons_self)
      obtain ⟨k₂, hk₂⟩ := ih (fun b hb => hUses b (List.mem_cons_of_mem _ hb))
      refine ⟨max k₁ k₂, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | htail
      · exact henkinChain_mono T₀ enum (Nat.le_max_left _ _) hk₁
      · exact henkinChain_mono T₀ enum (Nat.le_max_right _ _) (hk₂ b htail)
  intro Δ hUses hBot
  obtain ⟨K, hK⟩ := exists_stage Δ hUses
  exact henkinChain_consistent T₀ hCons hT₀ enum K hK hBot

/-- Union chain lemma for maximal consistent extensions in `CPRAExt`. -/
theorem chain_supportC {C : Set (Set (Fm CTm 0))} (chain : IsChain (· ⊆ ·) C)
    (live : C.Nonempty) {Γ : List (Fm CTm 0)} (h : UsesC (⋃₀ C) Γ) :
    ∃ s ∈ C, UsesC s Γ := by
  induction Γ with
  | nil =>
    obtain ⟨s, hs⟩ := live
    exact ⟨s, hs, by simp [UsesC]⟩
  | cons a Γ ih =>
    obtain ⟨s, hs, ha⟩ := Set.mem_sUnion.mp (h a List.mem_cons_self)
    obtain ⟨t, ht, rest⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have cmp : s ⊆ t ∨ t ⊆ s := by
      by_cases e : s = t
      · exact .inl e.subset
      · exact chain hs ht e
    rcases cmp with sub | sub
    · exact ⟨t, ht, by simpa [UsesC] using And.intro (sub ha) rest⟩
    · have keep : UsesC s Γ := fun b hb => sub (rest b hb)
      exact ⟨s, hs, by simpa [UsesC] using And.intro ha keep⟩

theorem zorn_extendC {T : Set (Fm CTm 0)} (ok : ConsistentC T) :
    ∃ S, T ⊆ S ∧ Maximal ConsistentC S := by
  apply zorn_subset_nonempty {S | ConsistentC S} _ T ok
  intro C good chain live
  refine ⟨⋃₀ C, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
  intro Γ h
  obtain ⟨s, hs, use⟩ := chain_supportC chain live h
  exact good hs use

theorem max_closeC {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) {Γ : List (Fm CTm 0)}
    {φ : Fm CTm 0} (use : UsesC S Γ) (proof : Γ ⊢[CPRAExt] φ) : φ ∈ S := by
  classical
  by_contra h
  have bad : ¬ ConsistentC (insert φ S) := fun ok =>
    h (max.2 ok (Set.subset_insert _ _) (Set.mem_insert _ _))
  unfold ConsistentC at bad
  push Not at bad
  obtain ⟨Δ, use', bot⟩ := bad
  let Δ' := Δ.filter (· ≠ φ)
  have hkeep : UsesC S (Γ ++ Δ') := by
    intro a ha
    rcases List.mem_append.mp ha with hΓ | hΔ'
    · exact use a hΓ
    · obtain ⟨mem, ne⟩ := List.mem_filter.mp hΔ'
      exact (Set.mem_insert_iff.mp (use' a mem)).resolve_left (of_decide_eq_true ne)
  have hsub : Δ ⊆ φ :: (Γ ++ Δ') := by
    intro a ha
    by_cases e : a = φ
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨ha, decide_eq_true e⟩)))
  exact max.1 hkeep (.impE (.impI (bot.weaken hsub)) (proof.weaken (by simp)))

theorem max_not_botC {S : Set (Fm CTm 0)} (ok : ConsistentC S) : Fm.bot ∉ S :=
  fun h => ok (Δ := [Fm.bot]) (by simp [UsesC, h]) Prf.hyp0

theorem max_refuteC {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) {φ : Fm CTm 0}
    (h : φ ∉ S) : ∃ Δ : List (Fm CTm 0), UsesC S Δ ∧ (Δ ⊢[CPRAExt] (φ ⟶ Fm.bot)) := by
  classical
  have bad : ¬ ConsistentC (insert φ S) := fun ok =>
    h (max.2 ok (Set.subset_insert _ _) (Set.mem_insert _ _))
  unfold ConsistentC at bad
  push Not at bad
  obtain ⟨Δ, use, bot⟩ := bad
  refine ⟨Δ.filter (· ≠ φ), ?_, .impI (bot.weaken ?_)⟩
  · intro a ha
    obtain ⟨mem, ne⟩ := List.mem_filter.mp ha
    exact (Set.mem_insert_iff.mp (use a mem)).resolve_left (of_decide_eq_true ne)
  · intro a ha
    by_cases e : a = φ
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, decide_eq_true e⟩)

theorem max_mem_or_neg {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) (φ : Fm CTm 0) :
    φ ∈ S ∨ (φ ⟶ Fm.bot) ∈ S := by
  by_cases h : φ ∈ S
  · exact .inl h
  · obtain ⟨Δ, use, denied⟩ := max_refuteC max h
    exact .inr (max_closeC max use denied)

theorem max_and_iff {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) (φ ψ : Fm CTm 0) :
    (φ ⋏ ψ) ∈ S ↔ φ ∈ S ∧ ψ ∈ S := by
  constructor
  · intro h
    exact ⟨max_closeC max (Γ := [φ ⋏ ψ]) (by simp [UsesC, h]) (.andE₁ Prf.hyp0),
           max_closeC max (Γ := [φ ⋏ ψ]) (by simp [UsesC, h]) (.andE₂ Prf.hyp0)⟩
  · rintro ⟨h₁, h₂⟩
    exact max_closeC max (Γ := [φ, ψ]) (by simp [UsesC, h₁, h₂]) (.andI Prf.hyp0 Prf.hyp1)

theorem max_or_iff {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) (φ ψ : Fm CTm 0) :
    (φ ⋎ ψ) ∈ S ↔ φ ∈ S ∨ ψ ∈ S := by
  constructor
  · intro h
    rcases max_mem_or_neg max φ with h₁ | hn₁
    · exact .inl h₁
    · refine .inr (max_closeC max (Γ := [φ ⋎ ψ, φ ⟶ Fm.bot]) (by simp [UsesC, h, hn₁]) ?_)
      exact .orE Prf.hyp0 (.botE _ (.impE Prf.hyp1.wk Prf.hyp0)) Prf.hyp0
  · rintro (h₁ | h₂)
    · exact max_closeC max (Γ := [φ]) (by simp [UsesC, h₁]) (.orI₁ Prf.hyp0)
    · exact max_closeC max (Γ := [ψ]) (by simp [UsesC, h₂]) (.orI₂ Prf.hyp0)

theorem max_imp_iff {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) (φ ψ : Fm CTm 0) :
    (φ ⟶ ψ) ∈ S ↔ (φ ∈ S → ψ ∈ S) := by
  constructor
  · intro h hφ
    exact max_closeC max (Γ := [φ ⟶ ψ, φ]) (by simp [UsesC, h, hφ]) (.impE Prf.hyp0 Prf.hyp1)
  · intro h
    rcases max_mem_or_neg max φ with hφ | hnφ
    · exact max_closeC max (Γ := [ψ]) (by simp [UsesC, h hφ]) (.impI Prf.hyp1)
    · exact max_closeC max (Γ := [φ ⟶ Fm.bot]) (by simp [UsesC, hnφ])
        (.impI (.botE _ (.impE Prf.hyp1 Prf.hyp0)))

theorem max_all_of_ex {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S)
    (hwit : ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S)
    (φ : Fm CTm 1) :
    Fm.all φ ∈ S ↔ ∀ t : CTm 0, φ.subst (Syn.inst t) ∈ S := by
  constructor
  · intro h t
    exact max_closeC max (Γ := [Fm.all φ]) (by simp [UsesC, h]) (.allE t Prf.hyp0)
  · intro h
    by_contra hnot
    rcases max_mem_or_neg max (Fm.all φ) with hmem | hneg
    · exact hnot hmem
    · have hex : Fm.ex (φ ⟶ Fm.bot) ∈ S := by
        refine max_closeC max (Γ := [Fm.all φ ⟶ Fm.bot]) (by simp [UsesC, hneg]) ?_
        refine .orE (.axm (.em (Fm.ex (φ ⟶ Fm.bot)))) Prf.hyp0 ?_
        refine .botE _ (.impE Prf.hyp1 ?_)
        refine .allI ?_
        refine .orE (.axm (.em φ)) Prf.hyp0 ?_
        refine .botE _ (.impE Prf.hyp1 ?_)
        refine .exI (Syn.var 0) ?_
        rw [Fm.subst_up_succ_inst]
        exact Prf.hyp0
      obtain ⟨t, ht⟩ := hwit (φ ⟶ Fm.bot) hex
      rw [Fm.subst_imp] at ht
      exact max_not_botC max.1
        (max_closeC max (Γ := [φ.subst (Syn.inst t) ⟶ Fm.bot, φ.subst (Syn.inst t)])
          (by simpa [UsesC, h t] using ht) (.impE Prf.hyp0 Prf.hyp1))

/-! ## Quotient `TermModel` and Truth Lemma -/

theorem s_evalSubst_eq {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) :
    ∀ {n : ℕ} (t : CTm n) {σ τ : Fin n → CTm 0},
      (∀ i, (σ i ≐ τ i) ∈ S) → (Syn.subst σ t ≐ Syn.subst τ t) ∈ S := by
  intro n t σ τ h
  let Γ : List (Fm CTm 0) := List.ofFn (fun i : Fin n => (σ i ≐ τ i))
  have use : UsesC S Γ := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h i
  let u₀ : CTm n := Syn.subst Fin.elim0 (Syn.subst σ t)
  have hu_const : ∀ ρ : Fin n → CTm 0, Syn.subst ρ u₀ = Syn.subst σ t := by
    intro ρ
    dsimp only [u₀]
    rw [Syn.subst_subst]
    have helim : (fun i : Fin 0 => Syn.subst ρ (Fin.elim0 i)) = Syn.var := funext fun i => i.elim0
    rw [helim, Syn.subst_id]
  let ψ : Fm CTm n := Fm.eq u₀ t
  have h1 : Γ ⊢[CPRAExt] ψ.subst σ := by
    change Γ ⊢[CPRAExt] Syn.subst σ u₀ ≐ Syn.subst σ t
    rw [hu_const σ]
    exact .eqRefl _
  have h2 := Prf.eqSubst ψ σ τ (fun i => .hyp (List.mem_ofFn.mpr ⟨i, rfl⟩)) h1
  change Γ ⊢[CPRAExt] Syn.subst τ u₀ ≐ Syn.subst τ t at h2
  rw [hu_const τ] at h2
  exact max_closeC max use h2

theorem s_subst_eq_iff {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) :
    ∀ {n : ℕ} (φ : Fm CTm n) {σ τ : Fin n → CTm 0},
      (∀ i, (σ i ≐ τ i) ∈ S) → (φ.subst σ ∈ S ↔ φ.subst τ ∈ S) := by
  intro n φ σ τ h
  let Γ : List (Fm CTm 0) := List.ofFn (fun i : Fin n => (σ i ≐ τ i))
  have use : UsesC S Γ := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h i
  constructor
  · intro hσ
    have use' : UsesC S (φ.subst σ :: Γ) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact hσ
      · exact use a ht
    exact max_closeC max use' (Prf.eqSubst φ σ τ
      (fun i => .hyp (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) Prf.hyp0)
  · intro hτ
    have use' : UsesC S (φ.subst τ :: Γ) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact hτ
      · exact use a ht
    exact max_closeC max use' (Prf.eqSubst φ τ σ
      (fun i => Prf.eqSymm (.hyp (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))) Prf.hyp0)

/-- Equality relation in a maximal consistent set `S`. -/
def termSetoid {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S) : Setoid (CTm 0) where
  r t u := (t ≐ u) ∈ S
  iseqv :=
    { refl := fun t => max_closeC max (Γ := []) (by simp [UsesC]) (.eqRefl t)
      symm := fun {x _} h => max_closeC max (Γ := [x ≐ _]) (by simp [UsesC, h]) (Prf.eqSymm Prf.hyp0)
      trans := fun {x y z} h₁ h₂ =>
        max_closeC max (Γ := [x ≐ y, y ≐ z]) (by simp [UsesC, h₁, h₂]) (Prf.eqTrans Prf.hyp0 Prf.hyp1) }

/-- Build a countable `PRAModel` from any maximal consistent Henkin extension `S`. -/
noncomputable def modelOfHenkin {S : Set (Fm CTm 0)} (max : Maximal ConsistentC S)
    (hwit : ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S) :
    { M : PRAModel // ∀ φ : Fm PTm 0, M.tm.Holds φ Fin.elim0 ↔ embedFm φ ∈ S } := by
  let st := termSetoid max
  let V := Quotient st
  have hNonempty : Nonempty V := ⟨Quotient.mk st (.app PR.zero Fin.elim0)⟩
  have hCountable : Countable V := Quotient.mk_surjective.countable
  have st_refl : ∀ t : CTm 0, (t ≐ t) ∈ S := fun t => st.iseqv.refl t
  let tmC : TermModel CTm V :=
    { eval := fun t e => Quotient.mk st (Syn.subst (fun i => Quotient.out (e i)) t)
      eval_var := fun i e => Quotient.out_eq (e i)
      eval_subst := fun σ t e => by
        dsimp
        rw [Syn.subst_subst]
        apply Quotient.sound
        change (Syn.subst _ t ≐ Syn.subst _ t) ∈ S
        apply s_evalSubst_eq max
        intro i
        exact (st.iseqv.symm (Quotient.mk_out (s := st) _) : (_ ≐ _) ∈ S) }
  have truth : ∀ {n : ℕ} (φ : Fm CTm n) (e : Fin n → V),
      tmC.Holds φ e ↔ φ.subst (fun i => Quotient.out (e i)) ∈ S := by
    intro n φ
    induction φ with
    | eq s t =>
      intro e
      dsimp [TermModel.Holds, tmC]
      exact Quotient.eq (r := st)
    | bot =>
      intro e
      exact ⟨False.elim, fun h => max_not_botC max.1 h⟩
    | and φ ψ ih₁ ih₂ =>
      intro e
      simpa [TermModel.Holds, ih₁, ih₂] using (max_and_iff max _ _).symm
    | or φ ψ ih₁ ih₂ =>
      intro e
      simpa [TermModel.Holds, ih₁, ih₂] using (max_or_iff max _ _).symm
    | imp φ ψ ih₁ ih₂ =>
      intro e
      simpa [TermModel.Holds, ih₁, ih₂] using (max_imp_iff max _ _).symm
    | all φ ih =>
      intro e
      dsimp [TermModel.Holds]
      have hInstEq : ∀ x : V,
          (φ.subst (fun i => Quotient.out (Fin.cases x e i)) ∈ S) ↔
            ((φ.subst (Syn.up (fun i => Quotient.out (e i)))).subst (Syn.inst (Quotient.out x)) ∈ S) := by
        intro x
        rw [Fm.subst_subst]
        refine s_subst_eq_iff max φ fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Syn.up]; exact st_refl _
        · simp [Syn.up, Syn.subst_inst_shift]; exact st_refl _
      simp_rw [ih, hInstEq]
      rw [max_all_of_ex max hwit]
      constructor
      · intro h t
        have heq : (Quotient.out (Quotient.mk st t) ≐ t) ∈ S :=
          Quotient.mk_out (s := st) t
        exact (s_subst_eq_iff max (φ.subst (Syn.up _)) fun i =>
          Fin.cases heq (fun j => st_refl _) i).1 (h (Quotient.mk st t))
      · intro h x
        exact h (Quotient.out x)
    | ex φ ih =>
      intro e
      dsimp [TermModel.Holds]
      have hInstEq : ∀ x : V,
          (φ.subst (fun i => Quotient.out (Fin.cases x e i)) ∈ S) ↔
            ((φ.subst (Syn.up (fun i => Quotient.out (e i)))).subst (Syn.inst (Quotient.out x)) ∈ S) := by
        intro x
        rw [Fm.subst_subst]
        refine s_subst_eq_iff max φ fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Syn.up]; exact st_refl _
        · simp [Syn.up, Syn.subst_inst_shift]; exact st_refl _
      simp_rw [ih, hInstEq]
      constructor
      · rintro ⟨x, hx⟩
        exact max_closeC max (Γ := [_]) (by simp [UsesC, hx]) (.exI (Quotient.out x) Prf.hyp0)
      · intro hex
        obtain ⟨t, ht⟩ := hwit _ hex
        refine ⟨Quotient.mk st t, ?_⟩
        have heq : (t ≐ Quotient.out (Quotient.mk st t)) ∈ S :=
          st.iseqv.symm (Quotient.mk_out (s := st) t)
        exact (s_subst_eq_iff max (φ.subst (Syn.up _)) fun i =>
          Fin.cases heq (fun j => st_refl _) i).1 ht
  let tm : TermModel PTm V :=
    { eval := fun t e => tmC.eval (embedTerm t) e
      eval_var := fun i e => tmC.eval_var i e
      eval_subst := fun σ t e => by simp [embedTerm_subst, tmC.eval_subst] }
  have holds_embed : ∀ {n : ℕ} (φ : Fm PTm n) (e : Fin n → V),
      tm.Holds φ e ↔ tmC.Holds (embedFm φ) e := by
    intro n φ
    induction φ with
    | eq s t => intro e; rfl
    | bot => intro e; rfl
    | and φ ψ ih₁ ih₂ => intro e; simp [embedFm, TermModel.Holds, ih₁, ih₂]
    | or φ ψ ih₁ ih₂ => intro e; simp [embedFm, TermModel.Holds, ih₁, ih₂]
    | imp φ ψ ih₁ ih₂ => intro e; simp [embedFm, TermModel.Holds, ih₁, ih₂]
    | all φ ih => intro e; simp [embedFm, TermModel.Holds, ih]
    | ex φ ih => intro e; simp [embedFm, TermModel.Holds, ih]
  have hValid : ∀ {k : ℕ} {a : Fm PTm k}, PRAAx k a → ∀ e : Fin k → V, tm.Holds a e := by
    intro k a ha e
    rw [holds_embed]
    refine tmC.sound (fun {m} {b} hb f => ?_) (Prf.axm (CPRAExt.pra ha)) e (fun _ hm => False.elim (List.not_mem_nil hm))
    rw [truth]
    exact max_closeC max (Γ := []) (by simp [UsesC]) (.ax hb (fun i => Quotient.out (f i)))
  refine ⟨⟨V, hNonempty, hCountable, tm, hValid⟩, fun φ => ?_⟩
  rw [holds_embed, truth]
  have hsub : ∀ σ : Fin 0 → CTm 0, (embedFm φ).subst σ = embedFm φ := fun σ => by
    rw [show σ = Syn.var from funext fun i => i.elim0, Fm.subst_id]
  rw [hsub]

/-! ## Completeness and transfer theorems for `CPRAAx` and `PRAAx` -/

/-- Completeness of classical `PRA` with respect to countable models of `iPRA`:
any sentence holding in every countable `PRAModel` is classically provable. -/
theorem cpra_of_models {φ : Fm PTm 0}
    (h : ∀ M : PRAModel, M.tm.Holds φ Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[CPRAAx] φ := by
  by_contra hNot
  have hBotNot : ¬ ([embedFm (φ ⟶ Fm.bot)] ⊢[CPRAExt] Fm.bot) := by
    intro hBot
    have hc : [φ ⟶ Fm.bot] ⊢[CPRAAx] Fm.bot :=
      cpraExt_conservative (Γ := [φ ⟶ Fm.bot]) (φ := Fm.bot) (by simpa [embedFm] using hBot)
    have hDne : ([] : List (Fm PTm 0)) ⊢[CPRAAx] ((φ ⟶ Fm.bot) ⟶ Fm.bot) ⟶ φ :=
      .impI (.orE (Prf.axm (Ax := CPRAAx) (Or.inr ⟨φ, rfl⟩)) Prf.hyp0
        (.botE _ (.impE Prf.hyp1 Prf.hyp0)))
    exact hNot (.impE hDne (.impI hc))
  let T₀ : Set (Fm CTm 0) := {embedFm (φ ⟶ Fm.bot)}
  have hT₀Cons : ConsistentC T₀ := by
    intro Δ hUses hBot
    apply hBotNot
    exact hBot.weaken fun a ha => by
      have := hUses a ha
      rw [Set.mem_singleton_iff] at this
      simp [this]
  have hT₀Bound : ∀ ψ ∈ T₀, maxConstFm ψ = 0 := by
    intro ψ hψ
    rw [Set.mem_singleton_iff] at hψ
    subst hψ
    exact maxConstFm_embedFm _
  letI : Nonempty (Fm CTm 1) := ⟨Fm.bot⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Fm CTm 1)
  have hU : ConsistentC (⋃ k : ℕ, (henkinChain T₀ enum k).1) :=
    henkinChain_union_consistent T₀ hT₀Cons hT₀Bound enum
  obtain ⟨S, hTS, hMax⟩ := zorn_extendC hU
  have hwit : ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S := by
    intro ψ hex
    obtain ⟨k, rfl⟩ := henum ψ
    set st := henkinChain T₀ enum k
    set ck := max st.2 (maxConstFm (enum k))
    have hAx : (Fm.ex (enum k) ⟶ (enum k).subst (Syn.inst (CTm.const ck))) ∈ S :=
      hTS (Set.mem_iUnion.mpr ⟨k + 1, Set.mem_insert _ _⟩)
    exact ⟨CTm.const ck, max_closeC hMax
      (Γ := [Fm.ex (enum k), Fm.ex (enum k) ⟶ (enum k).subst (Syn.inst (CTm.const ck))])
      (by simp [UsesC, hex, hAx]) (.impE Prf.hyp1 Prf.hyp0)⟩
  obtain ⟨M, hM⟩ := modelOfHenkin hMax hwit
  have hNegIn : embedFm (φ ⟶ Fm.bot) ∈ S :=
    hTS (Set.mem_iUnion.mpr ⟨0, by simp [henkinChain, T₀]⟩)
  have hNegHolds := (hM (φ ⟶ Fm.bot)).2 hNegIn
  exact hNegHolds (h M)

private theorem cpra_of_models_nil {n : ℕ} {φ : Fm PTm n}
    (h : ∀ M : PRAModel, ∀ e : Fin n → M.V, M.tm.Holds φ e) :
    ([] : List (Fm PTm n)) ⊢[CPRAAx] φ := by
  induction n with
  | zero =>
    exact cpra_of_models (fun M => h M Fin.elim0)
  | succ n ih =>
    have hall : ([] : List (Fm PTm n)) ⊢[CPRAAx] Fm.all φ :=
      ih fun M e x => h M (Fin.cases x e)
    have h' := Prf.allE (Syn.var 0) hall.shift
    simpa only [List.map_nil, Fm.subst_up_succ_inst] using h'

/-- Open-context completeness of classical `PRA` with respect to countable `PRAModel`s. -/
theorem cpra_of_models_open {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n}
    (h : ∀ M : PRAModel, ∀ e : Fin n → M.V, (∀ ψ ∈ Γ, M.tm.Holds ψ e) → M.tm.Holds φ e) :
    Γ ⊢[CPRAAx] φ := by
  induction Γ generalizing φ with
  | nil =>
    exact cpra_of_models_nil fun M e => h M e (fun _ hm => by contradiction)
  | cons ψ Γ ih =>
    exact .impE ((ih (φ := ψ ⟶ φ) fun M e hΓ hψ =>
      h M e fun χ hχ => (List.mem_cons.mp hχ).elim (fun hx => hx ▸ hψ) (hΓ χ)).wk) Prf.hyp0

/-- Closed `iPRA` existence criterion via countable `PRAModel`s for `Retained` sentences. -/
theorem pra_of_models {φ : Fm PTm 0} (hφ : Retained φ)
    (h : ∀ M : PRAModel, M.tm.Holds φ Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] φ :=
  retained_transfer (fun _ hm => by contradiction) hφ (cpra_of_models h)

/-- Open `iPRA` existence criterion via countable `PRAModel`s for `Retained` sequents. -/
theorem pra_of_models_open {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n}
    (hΓ : ∀ ψ ∈ Γ, Retained ψ) (hφ : Retained φ)
    (h : ∀ M : PRAModel, ∀ e : Fin n → M.V, (∀ ψ ∈ Γ, M.tm.Holds ψ e) → M.tm.Holds φ e) :
    Γ ⊢[PRAAx] φ :=
  retained_transfer hΓ hφ (cpra_of_models_open h)

/-- Standard numerals plus nonstandard elements of countable `PRAModel`s yield closed `∀ θ` in
`iPRA` for quantifier-free `θ`. -/
theorem pra_of_nonstandard_and_standard {θ : Fm PTm 1} (hθ : θ.QF)
    (hStd : ∀ k : ℕ, ([] : List (Fm PTm 0)) ⊢[PRAAx] θ.subst (Syn.inst (num k)))
    (hNon : ∀ (M : PRAModel) (x : M.V), M.Nonstandard x → M.tm.Holds θ ![x]) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all θ := by
  refine pra_of_models (.all (.qf hθ)) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by
    funext i; fin_cases i; rfl
  rw [hx]
  rcases M.standard_or_nonstandard x with ⟨k, rfl⟩ | hns
  · have hm := M.sound (hStd k) Fin.elim0 (fun _ hm => by contradiction)
    rw [M.tm.holds_subst] at hm
    have hev : (fun i : Fin 1 => M.tm.eval (Syn.inst (num k) i) Fin.elim0) = ![M.numVal k] := by
      funext i; fin_cases i; rfl
    rw [hev] at hm
    exact hm
  · exact hNon M x hns

#print axioms cpra_of_models
#print axioms cpra_of_models_open
#print axioms pra_of_models
#print axioms pra_of_models_open
#print axioms pra_of_nonstandard_and_standard

end LeanProofs.IPRA.Foundations.ModelCompleteness
