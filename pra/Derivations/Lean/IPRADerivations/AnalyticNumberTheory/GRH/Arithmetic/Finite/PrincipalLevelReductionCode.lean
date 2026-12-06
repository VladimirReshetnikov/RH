import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelReductionStep
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Foundations.TupleRecursion

/-! The bounded Gauss step on the encoded form, its representation
coordinates, and a flag for a completed reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReductionCode

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.TupleRecursion (congrPrj prj prj_tup subst_prj subst_tup tup)
open PrincipalLevelCenteredForm (amount centered)
open PrincipalLevelPositiveForm (initial trailingNat)
open PrincipalLevelQuadraticForm (Form discriminant middle shear swap value)
open PrincipalLevelReductionStep (State center exchange reduced valid valid_center valid_exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def fields (s : State n) : Fin 11 → PTm n :=
  ![s.a, s.form.leading.pos, s.form.leading.neg, s.form.middleHalf.pos, s.form.middleHalf.neg,
    s.form.trailing.pos, s.form.trailing.neg, s.x.pos, s.x.neg, s.y.pos, s.y.neg]

private def fromFields (f : Fin 11 → PTm n) : State n :=
  ⟨f 0, ⟨⟨f 1,f 2⟩, ⟨f 3,f 4⟩, ⟨f 5,f 6⟩⟩, ⟨f 7,f 8⟩, ⟨f 9,f 10⟩⟩

private theorem state_eta (s : State n) : fromFields (fields s) = s := rfl

def pack (flag : PTm n) (s : State n) : PTm n := pairT flag (tup (fields s))

def unpack (w : PTm n) : State n := fromFields fun i => prj i (sndT w)

def flag (w : PTm n) : PTm n := fstT w

def validAt (D p w : PTm n) : Fm PTm n := valid D p (unpack w)

def reducedAt (w : PTm n) : Fm PTm n := reduced (unpack w)

private def substitutions (D p : PTm n) (f : Fin 11 → PTm n) : Fin 13 → PTm n := Matrix.vecCons D (Matrix.vecCons p f)

private def validPattern : Fm PTm 13 := valid (var 0) (var 1) (fromFields fun i => var i.succ.succ)

private def reducedPattern : Fm PTm 11 := reduced (fromFields var)

private theorem valid_subst (D p : PTm n) (f : Fin 11 → PTm n) :
    validPattern.subst (substitutions D p f) = valid D p (fromFields f) := by
  simp only [validPattern, valid, Fm.subst_and, subst_le, ZT.subst_eq, ZT.subst_ofNat,
    discriminant, value, middle, ZT.subst_add, ZT.subst_mul, ZT.subst_sq, ZT.subst_natLit,
    PTm.subst_succ, PTm.subst_zero, fromFields, Syn.subst_var, substitutions,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]
  all_goals rfl

private theorem subst_signedLe {k : ℕ} (σ : Fin n → PTm k) (x y : ZT n) :
    (zle x y).subst σ = zle (x.subst σ) (y.subst σ) := by
  simp only [zle, subst_le, PTm.subst_add, ZT.subst]

private theorem reduced_subst (f : Fin 11 → PTm n) : reducedPattern.subst f = reduced (fromFields f) := by
  simp only [reducedPattern, reduced, Fm.subst_and, subst_signedLe, subst_le, trailingNat, middle,
    fromFields, ZT.subst_neg, ZT.subst_ofNat, ZT.subst_add, ZT.subst_natLit, PTm.subst_monus, Syn.subst_var]
  all_goals rfl

private theorem read_field (tag : PTm n) (s : State n) (i : Fin 11) :
    Γ ⊢[PRAAx] prj i (sndT (pack tag s)) ≐ fields s i :=
  (congrPrj i (snd_pair _ _)).eqTrans (prj_tup (fields s) i)

theorem flag_pack (tag : PTm n) (s : State n) : Γ ⊢[PRAAx] flag (pack tag s) ≐ tag := fst_pair _ _

theorem leading_pack (tag : PTm n) (s : State n) : Γ ⊢[PRAAx] (unpack (pack tag s)).a ≐ s.a :=
  read_field tag s 0

private theorem valid_fields (D p : PTm n) (f g : Fin 11 → PTm n)
    (equal : ∀ i, Γ ⊢[PRAAx] f i ≐ g i)
    (h : Γ ⊢[PRAAx] valid D p (fromFields f)) :
    Γ ⊢[PRAAx] valid D p (fromFields g) := by
  have ready : Γ ⊢[PRAAx] validPattern.subst (substitutions D p f) :=
    (valid_subst D p f).symm ▸ h
  have pointwise : ∀ i, Γ ⊢[PRAAx] substitutions D p f i ≐ substitutions D p g i := by
    intro i
    refine Fin.cases (.eqRefl _) (fun j => Fin.cases (.eqRefl _) equal j) i
  exact (valid_subst D p g) ▸ Prf.eqSubst validPattern _ _ pointwise ready

private theorem reduced_fields (f g : Fin 11 → PTm n) (equal : ∀ i, Γ ⊢[PRAAx] f i ≐ g i)
    (h : Γ ⊢[PRAAx] reduced (fromFields f)) :
    Γ ⊢[PRAAx] reduced (fromFields g) :=
  reduced_subst g ▸ Prf.eqSubst reducedPattern f g equal ((reduced_subst f).symm ▸ h)

theorem valid_pack (D p tag : PTm n) (s : State n) (h : Γ ⊢[PRAAx] valid D p s) :
    Γ ⊢[PRAAx] validAt D p (pack tag s) :=
  valid_fields D p (fields s) _ (fun i => (read_field tag s i).eqSymm) ((state_eta s).symm ▸ h)

theorem reduced_pack (tag : PTm n) (s : State n) (h : Γ ⊢[PRAAx] reduced s) :
    Γ ⊢[PRAAx] reducedAt (pack tag s) :=
  reduced_fields (fields s) _ (fun i => (read_field tag s i).eqSymm) ((state_eta s).symm ▸ h)

/-- Each iteration retains a completed form, or centers and then
commits or exchanges the current form. -/
def next (w : PTm n) : PTm n :=
  let s := unpack w
  let t := center s
  sel (eqb (flag w) one) w
    (sel (monus one (monus t.a (trailingNat t.form))) (pack one t) (pack zero (exchange s)))

/-- Completed states stay at the same exact code. -/
theorem next_stopped (w : PTm n) (h : Γ ⊢[PRAAx] flag w ≐ one) : Γ ⊢[PRAAx] next w ≐ w :=
  sel_one (eqb_of_eq h)

private theorem running_not_marked (w : PTm n) (h : Γ ⊢[PRAAx] flag w ≐ zero) :
    Γ ⊢[PRAAx] eqb (flag w) one ≐ zero :=
  eqb_of_ne (.impI (succ_ne_zero' _ (Prf.hyp0.eqSymm.eqTrans h.wk)))

theorem next_center (w : PTm n) (running : Γ ⊢[PRAAx] flag w ≐ zero)
    (done : Γ ⊢[PRAAx] le (unpack w).a (trailingNat (center (unpack w)).form)) :
    Γ ⊢[PRAAx] next w ≐ pack one (center (unpack w)) :=
  (sel_zero (running_not_marked w running)).eqTrans (sel_one ((congrMonus (.eqRefl _) done).eqTrans (monus_zero _)))

theorem next_exchange (w : PTm n) (running : Γ ⊢[PRAAx] flag w ≐ zero)
    (decreases : Γ ⊢[PRAAx] lt (trailingNat (center (unpack w)).form) (unpack w).a) :
    Γ ⊢[PRAAx] next w ≐ pack zero (exchange (unpack w)) :=
  (sel_zero (running_not_marked w running)).eqTrans (sel_zero (Common.one_le_monus_of_lt _ _ decreases))

private def mapForm {k : ℕ} (σ : Fin n → PTm k) (f : Form n) : Form k :=
  ⟨f.leading.subst σ, f.middleHalf.subst σ, f.trailing.subst σ⟩

private def mapState {k : ℕ} (σ : Fin n → PTm k) (s : State n) : State k :=
  ⟨Syn.subst σ s.a, mapForm σ s.form, s.x.subst σ, s.y.subst σ⟩

private theorem mapped_fields {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    (fun i => Syn.subst σ (fields s i)) = fields (mapState σ s) := by
  funext i
  fin_cases i <;> rfl

private theorem subst_pack {k : ℕ} (σ : Fin n → PTm k) (z : PTm n) (s : State n) :
    Syn.subst σ (pack z s) = pack (Syn.subst σ z) (mapState σ s) := by
  simp only [pack, subst_pairT, subst_tup, mapped_fields]

private theorem unpack_map {k : ℕ} (σ : Fin n → PTm k) (w : PTm n) :
    mapState σ (unpack w) = unpack (Syn.subst σ w) := by
  simp only [mapState, mapForm, unpack, fromFields, ZT.subst, subst_prj, subst_sndT]

private theorem subst_trailing {k : ℕ} (σ : Fin n → PTm k) (f : Form n) :
    Syn.subst σ (trailingNat f) = trailingNat (mapForm σ f) := by
  simp only [trailingNat, PTm.subst_monus, mapForm, ZT.subst]

private theorem center_map {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    mapState σ (center s) = center (mapState σ s) := by
  simp only [mapState, mapForm, center, centered, shear, value, middle, ZT.subst_add, ZT.subst_mul,
    ZT.subst_sub, ZT.subst_natLit, ZT.subst_sq, PrincipalLevelCenteredForm.subst_amount]

private theorem exchange_map {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    mapState σ (exchange s) = exchange (mapState σ s) := by
  unfold exchange
  rw [← center_map σ s]
  simp only [mapState, mapForm, swap, subst_trailing, ZT.subst_neg, ZT.subst_sub, ZT.subst_natLit]

@[simp] theorem subst_next {k : ℕ} (σ : Fin n → PTm k) (w : PTm n) :
    Syn.subst σ (next w) = next (Syn.subst σ w) := by
  have leading : Syn.subst σ (center (unpack w)).a = (center (unpack (Syn.subst σ w))).a :=
    congrArg State.a ((center_map σ (unpack w)).trans (congrArg center (unpack_map σ w)))
  have trailing : Syn.subst σ (trailingNat (center (unpack w)).form) =
      trailingNat (center (unpack (Syn.subst σ w))).form := by
    rw [subst_trailing]
    exact congrArg (fun s => trailingNat s.form) ((center_map σ (unpack w)).trans (congrArg center (unpack_map σ w)))
  simp only [next, sel, flag, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    PTm.subst_succ, PTm.subst_zero, subst_eqb, subst_fstT, subst_pack, leading, trailing,
    center_map, exchange_map, unpack_map]

@[simp] theorem subst_flag {k : ℕ} (σ : Fin n → PTm k) (w : PTm n) :
    Syn.subst σ (flag w) = flag (Syn.subst σ w) := by simp only [flag, subst_fstT]

@[simp] theorem subst_leading {k : ℕ} (σ : Fin n → PTm k) (w : PTm n) :
    Syn.subst σ (unpack w).a = (unpack (Syn.subst σ w)).a := congrArg State.a (unpack_map σ w)

@[simp] theorem subst_validAt {k : ℕ} (σ : Fin n → PTm k) (D p w : PTm n) :
    (validAt D p w).subst σ = validAt (Syn.subst σ D) (Syn.subst σ p) (Syn.subst σ w) := by
  have args : (fun i => Syn.subst σ (substitutions D p (fun j => prj j (sndT w)) i)) =
      substitutions (Syn.subst σ D) (Syn.subst σ p) (fun j => prj j (sndT (Syn.subst σ w))) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => ?_) j) i
    simp only [substitutions, Matrix.cons_val_succ, subst_prj, subst_sndT]
  simp only [validAt, unpack, ← valid_subst, Fm.subst_subst, args]

@[simp] theorem subst_reducedAt {k : ℕ} (σ : Fin n → PTm k) (w : PTm n) :
    (reducedAt w).subst σ = reducedAt (Syn.subst σ w) := by
  simp only [reducedAt, unpack, ← reduced_subst, Fm.subst_subst, subst_prj, subst_sndT]

/-- Encode the initial form and its representation of the prime at `(1, 0)`. -/
def initialWord (D p m : PTm n) : PTm n :=
  pack zero ⟨p, initial D p m, ZT.natLit 1, ZT.natLit 0⟩

@[simp] theorem subst_initialWord {k : ℕ} (σ : Fin n → PTm k) (D p m : PTm n) :
    Syn.subst σ (initialWord D p m) = initialWord (Syn.subst σ D) (Syn.subst σ p) (Syn.subst σ m) := by
  simp only [initialWord, subst_pack, mapState, mapForm, initial, PTm.subst_zero, ZT.subst_natLit,
    ZT.subst_ofNat, quo, subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReductionCode
