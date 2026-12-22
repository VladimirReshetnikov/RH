import IPRADerivations.DiophantineNumberTheory.BinaryQuadraticForms.ReductionStep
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
open PrincipalLevelCenteredForm (centered)
open PrincipalLevelPositiveForm (initial trailingNat)
open PrincipalLevelQuadraticForm (Form discriminant middle shear swap value)
open PrincipalLevelReductionStep (State center exchange reduced valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def fields (s : State n) : Fin 11 → PTm n :=
  ![s.a, s.form.leading.pos, s.form.leading.neg, s.form.middleHalf.pos, s.form.middleHalf.neg,
    s.form.trailing.pos, s.form.trailing.neg, s.x.pos, s.x.neg, s.y.pos, s.y.neg]

private def fromFields (f : Fin 11 → PTm n) : State n :=
  ⟨f 0, ⟨⟨f 1,f 2⟩, ⟨f 3,f 4⟩, ⟨f 5,f 6⟩⟩, ⟨f 7,f 8⟩, ⟨f 9,f 10⟩⟩

def pack (flag : PTm n) (s : State n) : PTm n := pairT flag (tup (fields s))

def unpack (w : PTm n) : State n := fromFields fun i => prj i (sndT w)

def flag (w : PTm n) : PTm n := fstT w

def validAt (D p w : PTm n) : Fm PTm n := valid D p (unpack w)

def reducedAt (w : PTm n) : Fm PTm n := reduced (unpack w)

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

private theorem valid_map {k : ℕ} (σ : Fin n → PTm k) (D p : PTm n) (s : State n) :
    (valid D p s).subst σ = valid (Syn.subst σ D) (Syn.subst σ p) (mapState σ s) := by
  simp only [valid, mapState, mapForm, Fm.subst_and, subst_le, ZT.subst_eq, ZT.subst_ofNat,
    discriminant, value, middle, ZT.subst_add, ZT.subst_mul, ZT.subst_sq, ZT.subst_natLit,
    PTm.subst_succ, PTm.subst_zero]

private theorem reduced_map {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    (reduced s).subst σ = reduced (mapState σ s) := by
  simp only [reduced, mapState, mapForm, Fm.subst_and, ZT.subst_zle, subst_le, subst_trailing,
    middle, ZT.subst_neg, ZT.subst_ofNat, ZT.subst_add, ZT.subst_natLit]

ipra_subst flag {k} [subst_fstT]

@[simp] theorem subst_leading {k : ℕ} (σ : Fin n → PTm k) (w : PTm n) :
    Syn.subst σ (unpack w).a = (unpack (Syn.subst σ w)).a := congrArg State.a (unpack_map σ w)

ipra_subst validAt {k} [valid_map, unpack_map]
ipra_subst reducedAt {k} [reduced_map, unpack_map]

private theorem fields_pack (tag : PTm n) (s : State n) (i : Fin 11) :
    Γ ⊢[PRAAx] fields s i ≐ prj i (sndT (pack tag s)) :=
  ((congrPrj i (snd_pair _ _)).eqTrans (prj_tup (fields s) i)).eqSymm

theorem flag_pack (tag : PTm n) (s : State n) : Γ ⊢[PRAAx] flag (pack tag s) ≐ tag := fst_pair _ _

theorem leading_pack (tag : PTm n) (s : State n) : Γ ⊢[PRAAx] (unpack (pack tag s)).a ≐ s.a :=
  (fields_pack tag s 0).eqSymm

-- Instantiate the state variables first by the original fields, then by their projections.
theorem valid_pack (D p tag : PTm n) (s : State n) (h : Γ ⊢[PRAAx] valid D p s) :
    Γ ⊢[PRAAx] validAt D p (pack tag s) := by
  let args (v : Fin 11 → PTm n) := Matrix.vecCons D (Matrix.vecCons p v)
  have eq : ∀ i, Γ ⊢[PRAAx] args (fields s) i ≐ args (fun j => prj j (sndT (pack tag s))) i := by
    intro i
    refine Fin.cases (.eqRefl _) (fun j => Fin.cases (.eqRefl _) (fields_pack tag s) j) i
  have transfer := Prf.eqSubst (valid (var 0) (var 1) (fromFields fun i => var i.succ.succ)) _ _ eq
  simp only [valid_map] at transfer
  exact transfer h

theorem reduced_pack (tag : PTm n) (s : State n) (h : Γ ⊢[PRAAx] reduced s) :
    Γ ⊢[PRAAx] reducedAt (pack tag s) := by
  have transfer := Prf.eqSubst (reduced (fromFields var)) (fields s) _ (fields_pack (Γ := Γ) tag s)
  simp only [reduced_map] at transfer
  exact transfer h

/-- Each iteration retains a completed form, or centers and then
commits or exchanges the current form. -/
def next (w : PTm n) : PTm n :=
  let s := unpack w
  let t := center s
  sel (eqb (flag w) one) w
    (sel (monus one (monus s.a (trailingNat t.form))) (pack one t) (pack zero (exchange s)))

/-- Completed states stay at the same exact code. -/
theorem next_stopped (w : PTm n) (h : Γ ⊢[PRAAx] flag w ≐ one) : Γ ⊢[PRAAx] next w ≐ w :=
  sel_one (eqb_of_eq h)

private theorem running_not_marked (w : PTm n) (h : Γ ⊢[PRAAx] flag w ≐ zero) :
    Γ ⊢[PRAAx] eqb (flag w) one ≐ zero :=
  eqb_zero_of_lt (Order.lt_succ_of_le (Common.le_of_eq_zero h))

theorem next_center (w : PTm n) (running : Γ ⊢[PRAAx] flag w ≐ zero)
    (done : Γ ⊢[PRAAx] le (unpack w).a (trailingNat (center (unpack w)).form)) :
    Γ ⊢[PRAAx] next w ≐ pack one (center (unpack w)) :=
  (sel_zero (running_not_marked w running)).eqTrans (sel_one (monus_eq_of_right_zero done))

theorem next_exchange (w : PTm n) (running : Γ ⊢[PRAAx] flag w ≐ zero)
    (decreases : Γ ⊢[PRAAx] lt (trailingNat (center (unpack w)).form) (unpack w).a) :
    Γ ⊢[PRAAx] next w ≐ pack zero (exchange (unpack w)) :=
  (sel_zero (running_not_marked w running)).eqTrans (sel_zero (Common.one_le_monus_of_lt _ _ decreases))

private theorem center_map {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    mapState σ (center s) = center (mapState σ s) := by
  simp only [mapState, mapForm, center, centered, shear, value, middle, ZT.subst_add, ZT.subst_mul,
    ZT.subst_sub, ZT.subst_natLit, ZT.subst_sq, PrincipalLevelCenteredForm.subst_amount]

private theorem exchange_map {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    mapState σ (exchange s) = exchange (mapState σ s) := by
  unfold exchange
  rw [← center_map σ s]
  simp only [mapState, mapForm, swap, subst_trailing, ZT.subst_neg, ZT.subst_sub, ZT.subst_natLit]

private theorem subst_tail {k : ℕ} (σ : Fin n → PTm k) (s : State n) :
    Syn.subst σ (trailingNat s.form) = trailingNat (mapState σ s).form :=
  subst_trailing σ s.form

ipra_subst next {k} [sel, subst_pack, subst_tail, center_map, exchange_map, unpack_map]

/-- Encode the initial form and its representation of the prime at `(1, 0)`. -/
def initialWord (D p m : PTm n) : PTm n :=
  pack zero ⟨p, initial D p m, ZT.natLit 1, ZT.natLit 0⟩

ipra_subst initialWord {k} [subst_pack, mapState, mapForm, initial, quo, subst_ap2]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReductionCode
