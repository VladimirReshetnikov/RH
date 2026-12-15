import IPRADerivations.Core.Header
import IPRADerivations.Core.Powers
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductionTactic
import IPRADerivations.Core.Search
import IPRADerivations.Core.SubstCommand

/-!
# Two-precision descent potential and dyadic harmonic blocks

General arithmetic infrastructure extracted from the two-precision descent and
dyadic lower-bound specialization arguments (`grh_ipra_proof/sections/rh_global.tex`,
lines 219–226):

1. **Nondecreasing profiles and plateau start (`nondecreasingProfile`, `plateauStart`)**:
   for a nondecreasing length profile `f(0, x) ≤ ⋯ ≤ f(e, x)`, bounded minimization
   `plateauStart f e x = μ t ≤ e, f(t, x) = f(e, x)` computes `a(f)` with
   `a(f) ≤ e`, `f(a(f), x) = f(e, x)`, and `f(t, x) < f(e, x)` for all `t < a(f)`.
2. **Two-precision descent potential (`descentPotential`)**:
   `P(f) = (e + 1) · f(e, x) + (e ∸ a(f))` strictly drops whenever either the top
   value drops (`g(e, y) < f(e, x)`) or an active step strictly lowers `g(k, y) < f(k, x)`
   at `k ≥ a(f)` with `g(e, y) ≤ f(e, x)`, and never increases under passive moves.
   Together with `sum_lt_of_le_and_lt`, finite families `∑_{i<m} P(F_i)` strictly decrease.
3. **Dyadic harmonic block lower bounds (`shiftedSum`, `dyadic_block_lower`, `dyadic_blocks_lower`)**:
   each dyadic block `[2^t, 2^{t+1})` with `(h + 1) · q(h, x) ≥ D` contributes at least
   `D / 2`, so `B` consecutive blocks `[2^{t₀}, 2^{t₀ + B})` give `B · D ≤ 2 · ∑ q`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Foundations.TwoPrecisionDescent

open_ipra
open LeanProofs.IPRA.Search (mu search_found search_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_one' {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_two' {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (two : PTm n) = two := by
  simp only [two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_up_shift' {m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift, Syn.shift_subst]; simp

private theorem shift_ap2 (f : PR 2) (a b : PTm n) :
    Syn.shift (ap2 f a b) = ap2 f (Syn.shift a) (Syn.shift b) :=
  subst_ap2 _ f a b

private theorem shift_add (a b : PTm n) :
    Syn.shift (a + b) = Syn.shift a + Syn.shift b :=
  PTm.subst_add _ a b

private theorem shift_two : Syn.shift (two : PTm n) = two :=
  subst_two' _

/-! ## Section 1: Nondecreasing Profiles and Plateau Start `a(f)` -/

/-- `f(·, x)` is nondecreasing on `0, ..., e`: `t < e → f(t, x) ≤ f(t + 1, x)`. -/
def nondecreasingProfile (f : PTm 2) (e x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift e) ⟶
    le (inst2 f (var 0) (Syn.shift x)) (inst2 f (succ (var 0)) (Syn.shift x)))

@[simp] theorem subst_nondecreasingProfile {m : ℕ} (σ : Fin n → PTm m)
    (f : PTm 2) (e x : PTm n) :
    (nondecreasingProfile f e x).subst σ =
      nondecreasingProfile f (Syn.subst σ e) (Syn.subst σ x) := by
  simp only [nondecreasingProfile, Fm.subst_all, Fm.subst_imp, subst_lt, subst_le,
    subst_inst2, PTm.subst_succ, Syn.subst_var, Syn.up_zero, subst_up_shift']

theorem nondecreasing_step {f : PTm 2} {e x t : PTm n}
    (hnd : Γ ⊢[PRAAx] nondecreasingProfile f e x) (ht : Γ ⊢[PRAAx] lt t e) :
    Γ ⊢[PRAAx] le (inst2 f t x) (inst2 f (succ t) x) := by
  have h := Prf.allE t hnd
  simp only [nondecreasingProfile, Fm.subst_imp, subst_lt, subst_le, subst_inst2,
    PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h.impE ht

/-- Monotonicity across arbitrary indices `t₁ ≤ t₂ ≤ e` on a nondecreasing profile. -/
theorem nondecreasing_le {f : PTm 2} {e x t₁ t₂ : PTm n}
    (hnd : Γ ⊢[PRAAx] nondecreasingProfile f e x)
    (h12 : Γ ⊢[PRAAx] le t₁ t₂) (h2e : Γ ⊢[PRAAx] le t₂ e) :
    Γ ⊢[PRAAx] le (inst2 f t₁ x) (inst2 f t₂ x) := by
  let P : Fm PTm (n + 1) :=
    le (Syn.shift t₁ + var 0) (Syn.shift e) ⟶
      le (inst2 f (Syn.shift t₁) (Syn.shift x)) (inst2 f (Syn.shift t₁ + var 0) (Syn.shift x))
  have atDiff : Γ ⊢[PRAAx] P.subst (Syn.inst (monus t₂ t₁)) := by
    refine qfIndUpTo (monus t₂ t₁) ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
    · simp only [P, Fm.subst_imp, subst_le, subst_inst2, PTm.subst_add, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      refine .impI (le_congr (.eqRefl _) (congrInst2 f (add_zero t₁).eqSymm (.eqRefl x)) (le_refl _))
    · simp only [P, Fm.subst_imp, subst_le, subst_inst2, PTm.subst_add, PTm.subst_succ,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI (.impI ?_)
      let t1' := Syn.shift t₁
      let x' := Syn.shift x
      let e' := Syn.shift e
      let d : PTm (n + 1) := var 0
      let Δ := le (t1' + succ d) e' :: lt d (Syn.shift (monus t₂ t₁)) :: P :: Γ.map Fm.shift
      have hk_lt : Δ ⊢[PRAAx] lt (t1' + d) e' :=
        le_congr (add_succ t1' d) (.eqRefl e') (Prf.hyp0 : Δ ⊢[PRAAx] _)
      have hk_le : Δ ⊢[PRAAx] le (t1' + d) e' := le_of_lt hk_lt
      have hnd_s : Γ.map Fm.shift ⊢[PRAAx] nondecreasingProfile f e' x' := by
        simpa only [e', x', Fm.shift, Syn.shift, subst_nondecreasingProfile] using hnd.shift
      have hnd' : Δ ⊢[PRAAx] nondecreasingProfile f e' x' := hnd_s.wk.wk.wk
      have ih : Δ ⊢[PRAAx] le (inst2 f t1' x') (inst2 f (t1' + d) x') :=
        (Prf.hyp1 : (lt d (Syn.shift (monus t₂ t₁)) :: P :: Γ.map Fm.shift) ⊢[PRAAx] _).wk.impE hk_le
      have step : Δ ⊢[PRAAx] le (inst2 f (t1' + d) x') (inst2 f (succ (t1' + d)) x') :=
        nondecreasing_step hnd' hk_lt
      exact le_trans ih (le_congr (.eqRefl _) (congrInst2 f (add_succ t1' d).eqSymm (.eqRefl x')) step)
  simp only [P, Fm.subst_imp, subst_le, subst_inst2, PTm.subst_add, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at atDiff
  exact le_congr (.eqRefl _) (congrInst2 f (eq_add_of_le h12).eqSymm (.eqRefl x))
    (atDiff.impE (le_congr (eq_add_of_le h12) (.eqRefl e) h2e))

/-- Test body `|f(t, x) - f(e, x)|` encoded on `(t, pairT e x)`. -/
def plateauTest (f : PTm 2) : PTm 2 :=
  monus (inst2 f (var 0) (sndT (var 1))) (inst2 f (fstT (var 1)) (sndT (var 1))) +
    monus (inst2 f (fstT (var 1)) (sndT (var 1))) (inst2 f (var 0) (sndT (var 1)))

theorem inst2_plateauTest (f : PTm 2) (t e x : PTm n) :
    Γ ⊢[PRAAx] inst2 (plateauTest f) t (pairT e x) ≐
      monus (inst2 f t x) (inst2 f e x) + monus (inst2 f e x) (inst2 f t x) := by
  rw [inst2]
  simp only [plateauTest, PTm.subst_add, PTm.subst_monus, subst_inst2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAdd
    (congrMonus (congrInst2 f (.eqRefl t) (snd_pair e x))
      (congrInst2 f (fst_pair e x) (snd_pair e x)))
    (congrMonus (congrInst2 f (fst_pair e x) (snd_pair e x))
      (congrInst2 f (.eqRefl t) (snd_pair e x)))

private theorem plateauTest_eq_zero_of_eq {f : PTm 2} {t e x : PTm n}
    (h : Γ ⊢[PRAAx] inst2 f t x ≐ inst2 f e x) :
    Γ ⊢[PRAAx] inst2 (plateauTest f) t (pairT e x) ≐ zero := by
  have h1 : Γ ⊢[PRAAx] monus (inst2 f t x) (inst2 f e x) ≐ zero :=
    (congrMonus h (.eqRefl _)).eqTrans (monus_self _)
  have h2 : Γ ⊢[PRAAx] monus (inst2 f e x) (inst2 f t x) ≐ zero :=
    (congrMonus (.eqRefl _) h).eqTrans (monus_self _)
  exact (inst2_plateauTest f t e x).eqTrans ((congrAdd h1 h2).eqTrans (add_zero zero))

private theorem eq_of_plateauTest_eq_zero {f : PTm 2} {t e x : PTm n}
    (h : Γ ⊢[PRAAx] inst2 (plateauTest f) t (pairT e x) ≐ zero) :
    Γ ⊢[PRAAx] inst2 f t x ≐ inst2 f e x := by
  have hz := (inst2_plateauTest f t e x).eqSymm.eqTrans h
  have h1 : Γ ⊢[PRAAx] monus (inst2 f t x) (inst2 f e x) ≐ zero := Common.add_eq_zero_left hz
  have h2 : Γ ⊢[PRAAx] monus (inst2 f e x) (inst2 f t x) ≐ zero := Common.add_eq_zero_right hz
  exact le_antisymm h1 h2

/-- The plateau start `a(f) = min { t ≤ e | f(t, x) = f(e, x) }`. -/
def plateauStart (f : PTm 2) (e x : PTm n) : PTm n :=
  mu (plateauTest f) (succ e) (pairT e x)

@[simp] theorem subst_plateauStart {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (e x : PTm n) :
    Syn.subst σ (plateauStart f e x) = plateauStart f (Syn.subst σ e) (Syn.subst σ x) := by
  simp only [plateauStart, subst_ap2, PTm.subst_succ, subst_pairT]

private theorem plateauStart_core (f : PTm 2) (e x : PTm n) :
    Γ ⊢[PRAAx] lt (plateauStart f e x) (succ e) ⋏
      ((inst2 (plateauTest f) (plateauStart f e x) (pairT e x) ≐ zero) ⋏
        le (plateauStart f e x) e) :=
  search_found (f := plateauTest f) (N := succ e) (i := e) (x := pairT e x)
    (plateauTest_eq_zero_of_eq (.eqRefl _)) (le_refl (succ e))

theorem plateauStart_le (f : PTm 2) (e x : PTm n) :
    Γ ⊢[PRAAx] le (plateauStart f e x) e :=
  (plateauStart_core f e x).andE₂.andE₂

theorem plateauStart_eq_top (f : PTm 2) (e x : PTm n) :
    Γ ⊢[PRAAx] inst2 f (plateauStart f e x) x ≐ inst2 f e x :=
  eq_of_plateauTest_eq_zero (plateauStart_core f e x).andE₂.andE₁

theorem plateauStart_minimal {f : PTm 2} {e x t : PTm n}
    (ht : Γ ⊢[PRAAx] lt t (plateauStart f e x)) :
    Γ ⊢[PRAAx] neg (inst2 f t x ≐ inst2 f e x) := by
  have hm := search_minimal (f := plateauTest f) (N := succ e) (i := t) (x := pairT e x) ht
  exact .impI (.impE hm.wk (plateauTest_eq_zero_of_eq Prf.hyp0))

theorem plateauStart_le_of_eq {f : PTm 2} {e x t : PTm n}
    (heq : Γ ⊢[PRAAx] inst2 f t x ≐ inst2 f e x) :
    Γ ⊢[PRAAx] le (plateauStart f e x) t := by
  refine .orE (lt_or_le t (plateauStart f e x)) ?_ Prf.hyp0
  exact .botE _ (.impE (plateauStart_minimal Prf.hyp0) heq.wk)

theorem plateauStart_lt_before {f : PTm 2} {e x t : PTm n}
    (hnd : Γ ⊢[PRAAx] nondecreasingProfile f e x)
    (ht : Γ ⊢[PRAAx] lt t (plateauStart f e x)) :
    Γ ⊢[PRAAx] lt (inst2 f t x) (inst2 f e x) := by
  have hle : Γ ⊢[PRAAx] le (inst2 f t x) (inst2 f e x) :=
    nondecreasing_le hnd (le_trans (le_of_lt ht) (plateauStart_le f e x)) (le_refl e)
  exact .orE (lt_or_eq_of_le hle) Prf.hyp0 (.botE _ (.impE (plateauStart_minimal ht).wk Prf.hyp0))

/-! ## Section 2: Descent Potential `P(f) = (e + 1) · f(e) + (e ∸ a(f))` -/

/-- Two-precision descent potential `P(f) = (e + 1) · f(e, x) + (e ∸ a(f))`. -/
def descentPotential (f : PTm 2) (e x : PTm n) : PTm n :=
  (e + one) * inst2 f e x + monus e (plateauStart f e x)

@[simp] theorem subst_descentPotential {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (e x : PTm n) :
    Syn.subst σ (descentPotential f e x) =
      descentPotential f (Syn.subst σ e) (Syn.subst σ x) := by
  simp only [descentPotential, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_inst2,
    subst_plateauStart, subst_one']

/-- Top drop `g(e, y) < f(e, x)` strictly lowers `descentPotential`. -/
theorem potential_strict_drop_of_top_drop (f g : PTm 2) (e x y : PTm n)
    (htop : Γ ⊢[PRAAx] lt (inst2 g e y) (inst2 f e x)) :
    Γ ⊢[PRAAx] lt (descentPotential g e y) (descentPotential f e x) := by
  unfold descentPotential
  have hmon : Γ ⊢[PRAAx] le (monus e (plateauStart g e y)) e :=
    Common.monus_le_self e (plateauStart g e y)
  have htop' : Γ ⊢[PRAAx] le (inst2 g e y + one) (inst2 f e x) :=
    le_congr (succ_eq_add_one _) (.eqRefl _) htop
  ipra_le sl hmon + (𝔞 e + 1) * sl htop' + sl (zero_le (monus e (plateauStart f e x)))

/-- **Active descent step**: if `g` and `f` are nondecreasing, `g(e, y) ≤ f(e, x)`, and at some
`k` with `a(f) ≤ k ≤ e` we have a strict drop `g(k, y) < f(k, x)`, then `P(g) < P(f)`. -/
theorem potential_strict_drop_of_active (f g : PTm 2) (e k x y : PTm n)
    (hnd_f : Γ ⊢[PRAAx] nondecreasingProfile f e x)
    (hnd_g : Γ ⊢[PRAAx] nondecreasingProfile g e y)
    (htop : Γ ⊢[PRAAx] le (inst2 g e y) (inst2 f e x))
    (hak : Γ ⊢[PRAAx] le (plateauStart f e x) k)
    (hke : Γ ⊢[PRAAx] le k e)
    (hdrop : Γ ⊢[PRAAx] lt (inst2 g k y) (inst2 f k x)) :
    Γ ⊢[PRAAx] lt (descentPotential g e y) (descentPotential f e x) := by
  refine .orE (lt_or_eq_of_le htop)
    (potential_strict_drop_of_top_drop f g e x y Prf.hyp0) ?_
  let Δ := (inst2 g e y ≐ inst2 f e x) :: Γ
  have heqf : Δ ⊢[PRAAx] inst2 f k x ≐ inst2 f e x :=
    le_antisymm (nondecreasing_le hnd_f.wk hke.wk (le_refl e))
      (le_congr (plateauStart_eq_top f e x) (.eqRefl _) (nondecreasing_le hnd_f.wk hak.wk hke.wk))
  have hgk_lt : Δ ⊢[PRAAx] lt (inst2 g k y) (inst2 g e y) :=
    lt_congr (.eqRefl _) (heqf.eqTrans Prf.hyp0.eqSymm) hdrop.wk
  have hka : Δ ⊢[PRAAx] lt k (plateauStart g e y) := by
    refine .orE (lt_or_le k (plateauStart g e y)) Prf.hyp0 ?_
    have hge_le_gk : (le (plateauStart g e y) k :: Δ) ⊢[PRAAx] le (inst2 g e y) (inst2 g k y) :=
      le_congr (plateauStart_eq_top g e y) (.eqRefl _) (nondecreasing_le hnd_g.wk.wk Prf.hyp0 hke.wk.wk)
    exact le_lt_absurd _ hge_le_gk hgk_lt.wk
  have ha_lt : Δ ⊢[PRAAx] lt (plateauStart f e x) (plateauStart g e y) :=
    lt_of_le_of_lt hak.wk hka
  have haf : Δ ⊢[PRAAx] plateauStart f e x + monus e (plateauStart f e x) ≐ e :=
    (eq_add_of_le (plateauStart_le f e x)).eqSymm
  have hag : Δ ⊢[PRAAx] plateauStart g e y + monus e (plateauStart g e y) ≐ e :=
    (eq_add_of_le (plateauStart_le g e y)).eqSymm
  unfold descentPotential
  ipra_le sl ha_lt with (𝔞 e + 1) * natEq Prf.hyp0 + natEq hag - natEq haf

/-- **Passive descent step**: if `g(e, y) ≤ f(e, x)`, and whenever `g(e, y) = f(e, x)` every
`t < a(f)` has `g(t, y) < f(e, x)`, then `P(g) ≤ P(f)`. -/
theorem potential_le_of_passive (f g : PTm 2) (e x y : PTm n)
    (htop : Γ ⊢[PRAAx] le (inst2 g e y) (inst2 f e x))
    (hpas : Γ ⊢[PRAAx] lt (inst2 g e y) (inst2 f e x) ⋎
      .all (lt (var 0) (Syn.shift (plateauStart f e x)) ⟶
        lt (inst2 g (var 0) (Syn.shift y)) (inst2 f (Syn.shift e) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (descentPotential g e y) (descentPotential f e x) := by
  refine .orE hpas (le_of_lt (potential_strict_drop_of_top_drop f g e x y Prf.hyp0)) ?_
  let Δ := (.all (lt (var 0) (Syn.shift (plateauStart f e x)) ⟶
    lt (inst2 g (var 0) (Syn.shift y)) (inst2 f (Syn.shift e) (Syn.shift x)))) :: Γ
  refine .orE (lt_or_eq_of_le htop.wk)
    (le_of_lt (potential_strict_drop_of_top_drop f g e x y Prf.hyp0)) ?_
  let Δ₂ := (inst2 g e y ≐ inst2 f e x) :: Δ
  have ha_le : Δ₂ ⊢[PRAAx] le (plateauStart f e x) (plateauStart g e y) := by
    refine .orE (lt_or_le (plateauStart g e y) (plateauStart f e x)) ?_ Prf.hyp0
    let Δ₃ := lt (plateauStart g e y) (plateauStart f e x) :: Δ₂
    have hlt_ag := Prf.allE (plateauStart g e y) ((Prf.hyp1 : Δ₂ ⊢[PRAAx] _).wk : Δ₃ ⊢[PRAAx] _)
    simp only [Fm.subst_imp, subst_lt, subst_inst2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] at hlt_ag
    have h1 := hlt_ag.impE Prf.hyp0
    have h2 : Δ₃ ⊢[PRAAx] inst2 g (plateauStart g e y) y ≐ inst2 f e x :=
      (plateauStart_eq_top g e y).eqTrans Prf.hyp1
    exact .botE _ (lt_irrefl _ _ (lt_congr h2 (.eqRefl _) h1))
  have haf : Δ₂ ⊢[PRAAx] plateauStart f e x + monus e (plateauStart f e x) ≐ e :=
    (eq_add_of_le (plateauStart_le f e x)).eqSymm
  have hag : Δ₂ ⊢[PRAAx] plateauStart g e y + monus e (plateauStart g e y) ≐ e :=
    (eq_add_of_le (plateauStart_le g e y)).eqSymm
  unfold descentPotential
  ipra_le sl ha_le with (𝔞 e + 1) * natEq Prf.hyp0 + natEq hag - natEq haf

/-- **Pointwise passive step**: if `f` is nondecreasing, `g(e, y) ≤ f(e, x)`, and `g(t, y) ≤ f(t, x)`
for all `t < a(f)`, then `P(g) ≤ P(f)`. -/
theorem potential_le_of_pointwise_le (f g : PTm 2) (e x y : PTm n)
    (hnd_f : Γ ⊢[PRAAx] nondecreasingProfile f e x)
    (htop : Γ ⊢[PRAAx] le (inst2 g e y) (inst2 f e x))
    (hpt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (plateauStart f e x)) ⟶
      le (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (descentPotential g e y) (descentPotential f e x) := by
  refine potential_le_of_passive f g e x y htop (.orI₂ (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift (plateauStart f e x)) :: Γ.map Fm.shift
  have hnd' : Δ ⊢[PRAAx] nondecreasingProfile f (Syn.shift e) (Syn.shift x) := by
    simpa only [Fm.shift, Syn.shift, subst_nondecreasingProfile] using hnd_f.shift.wk
  have hpeq : Δ ⊢[PRAAx] Syn.shift (plateauStart f e x) ≐ plateauStart f (Syn.shift e) (Syn.shift x) := by
    simp only [Syn.shift, subst_plateauStart]; exact .eqRefl _
  have hlt_a : Δ ⊢[PRAAx] lt (var 0) (plateauStart f (Syn.shift e) (Syn.shift x)) :=
    lt_congr (.eqRefl _) hpeq (Prf.hyp0 : Δ ⊢[PRAAx] _)
  have hle_pt : Δ ⊢[PRAAx] le (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x)) :=
    hpt.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] _)
  exact lt_of_le_of_lt hle_pt (plateauStart_lt_before hnd' hlt_a)

/-- **Strict finite-sum comparison**: if `g(i, y) ≤ f(i, x)` for all `i < m` and
`g(i₀, y) < f(i₀, x)` at some `i₀ < m`, then `∑_{i<m} g(i, y) < ∑_{i<m} f(i, x)`. -/
theorem sum_lt_of_le_and_lt (g f : PTm 2) (m i₀ x y : PTm n)
    (hi₀ : Γ ⊢[PRAAx] lt i₀ m)
    (hle : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      le (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x))))
    (hlt : Γ ⊢[PRAAx] lt (inst2 g i₀ y) (inst2 f i₀ x)) :
    Γ ⊢[PRAAx] lt (ap2 (sumF g) m y) (ap2 (sumF f) m x) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF g) (var 0) (Syn.shift y)) (ap2 (sumF f) (var 0) (Syn.shift x)) ⋏
      (lt (Syn.shift i₀) (var 0) ⟶
        lt (ap2 (sumF g) (var 0) (Syn.shift y)) (ap2 (sumF f) (var 0) (Syn.shift x)))
  have at_m : Γ ⊢[PRAAx] P.subst (Syn.inst m) := by
    refine qfIndUpTo m ⟨le_QF _ _, ⟨le_QF _ _, le_QF _ _⟩⟩ ?_ ?_
    · simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      refine .andI (le_congr (sum_zero g y).eqSymm (sum_zero f x).eqSymm (le_refl zero))
        (.impI (lt_zero_absurd _ Prf.hyp0))
    · simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, subst_ap2, PTm.subst_succ,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ := lt (var 0) (Syn.shift m) :: P :: Γ.map Fm.shift
      have hk_m : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
      have hk_term : Δ ⊢[PRAAx]
          le (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x)) :=
        hle.allOpen.wk.wk.impE hk_m
      have ih_le : Δ ⊢[PRAAx]
          le (ap2 (sumF g) (var 0) (Syn.shift y)) (ap2 (sumF f) (var 0) (Syn.shift x)) :=
        Prf.hyp1.andE₁
      have ih_lt : Δ ⊢[PRAAx] lt (Syn.shift i₀) (var 0) ⟶
          lt (ap2 (sumF g) (var 0) (Syn.shift y)) (ap2 (sumF f) (var 0) (Syn.shift x)) :=
        Prf.hyp1.andE₂
      have step_le := le_congr (sum_succ' g (var 0) _).eqSymm (sum_succ' f (var 0) _).eqSymm
        (add_le_add₂ ih_le hk_term)
      refine .andI step_le (.impI (.orE (lt_succ_cases (Prf.hyp0 : (lt (Syn.shift i₀) (succ (var 0)) :: Δ) ⊢[PRAAx] _)) ?_ ?_))
      · let Δ₁ := lt (Syn.shift i₀) (var 0) :: lt (Syn.shift i₀) (succ (var 0)) :: Δ
        have ih' : Δ₁ ⊢[PRAAx] lt (ap2 (sumF g) (var 0) (Syn.shift y)) (ap2 (sumF f) (var 0) (Syn.shift x)) :=
          (ih_lt.wk.wk : Δ₁ ⊢[PRAAx] _).impE Prf.hyp0
        exact lt_congr (sum_succ' g (var 0) _).eqSymm (sum_succ' f (var 0) _).eqSymm
          (by ipra_le sl ih' + sl (hk_term.wk.wk : Δ₁ ⊢[PRAAx] _))
      · let Δ₂ := ((Syn.shift i₀ ≐ var 0) :: lt (Syn.shift i₀) (succ (var 0)) :: Δ)
        have hlt_s : Γ.map Fm.shift ⊢[PRAAx]
            lt (inst2 g (Syn.shift i₀) (Syn.shift y)) (inst2 f (Syn.shift i₀) (Syn.shift x)) := by
          simpa only [Fm.shift, Syn.shift, subst_lt, subst_inst2] using hlt.shift
        have hlt' : Δ₂ ⊢[PRAAx]
            lt (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x)) :=
          lt_congr (congrInst2 g Prf.hyp0 (.eqRefl _)) (congrInst2 f Prf.hyp0 (.eqRefl _))
            hlt_s.wk.wk.wk.wk
        exact lt_congr (sum_succ' g (var 0) _).eqSymm (sum_succ' f (var 0) _).eqSymm
          (by ipra_le sl (ih_le.wk.wk : Δ₂ ⊢[PRAAx] _) + sl hlt')
  simp only [P, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at at_m
  exact at_m.andE₂.impE hi₀

/-- Total potential `∑_{i<m} P(F_i)` strictly decreases whenever every profile `i < m`
does not increase its potential and one active coordinate `i₀ < m` strictly decreases. -/
theorem total_potential_strict_drop (g f : PTm 2) (m i₀ x y : PTm n)
    (hi₀ : Γ ⊢[PRAAx] lt i₀ m)
    (hle : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      le (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x))))
    (hlt : Γ ⊢[PRAAx] lt (inst2 g i₀ y) (inst2 f i₀ x)) :
    Γ ⊢[PRAAx] lt (ap2 (sumF g) m y) (ap2 (sumF f) m x) :=
  sum_lt_of_le_and_lt g f m i₀ x y hi₀ hle hlt

/-! ## Section 3: Dyadic Harmonic Block Lower Bounds -/

/-- Shifted summation body `q(fst z + j, snd z)`. -/
def shiftedSumBody (q : PTm 2) : PTm 2 :=
  inst2 q (fstT (var 1) + var 0) (sndT (var 1))

/-- Sum `∑_{j < len} q(a + j, x)`. -/
def shiftedSum (q : PTm 2) (a len x : PTm n) : PTm n :=
  ap2 (sumF (shiftedSumBody q)) len (pairT a x)

@[simp] theorem subst_shiftedSum {m : ℕ} (σ : Fin n → PTm m) (q : PTm 2) (a len x : PTm n) :
    Syn.subst σ (shiftedSum q a len x) =
      shiftedSum q (Syn.subst σ a) (Syn.subst σ len) (Syn.subst σ x) := by
  simp only [shiftedSum, subst_ap2, subst_pairT]

theorem inst2_shiftedSumBody (q : PTm 2) (a j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedSumBody q) j (pairT a x) ≐ inst2 q (a + j) x := by
  rw [inst2]
  simp only [shiftedSumBody, subst_inst2, PTm.subst_add, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 q (congrAdd (fst_pair a x) (.eqRefl j)) (snd_pair a x)

theorem shiftedSum_zero (q : PTm 2) (a x : PTm n) :
    Γ ⊢[PRAAx] shiftedSum q a zero x ≐ zero :=
  sum_zero (shiftedSumBody q) (pairT a x)

theorem shiftedSum_succ (q : PTm 2) (a k x : PTm n) :
    Γ ⊢[PRAAx] shiftedSum q a (succ k) x ≐ shiftedSum q a k x + inst2 q (a + k) x :=
  (sum_succ' (shiftedSumBody q) k (pairT a x)).eqTrans
    (congrAdd (.eqRefl _) (inst2_shiftedSumBody q a k x))

/-- Splitting a shifted sum into two contiguous blocks `[a, a+m)` and `[a+m, a+m+k)`. -/
theorem shiftedSum_add (q : PTm 2) (a m k x : PTm n) :
    Γ ⊢[PRAAx] shiftedSum q a (m + k) x ≐
      shiftedSum q a m x + shiftedSum q (a + m) k x := by
  let P : Fm PTm (n + 1) :=
    shiftedSum q (Syn.shift a) (Syn.shift m + var 0) (Syn.shift x) ≐
      shiftedSum q (Syn.shift a) (Syn.shift m) (Syn.shift x) +
        shiftedSum q (Syn.shift a + Syn.shift m) (var 0) (Syn.shift x)
  have at_k : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine PRA.qfInd P trivial ?_ ?_ |>.allE k
    · simp only [P, Fm.subst_eq, subst_shiftedSum, PTm.subst_add, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      exact (congrAp2 (sumF (shiftedSumBody q)) (add_zero m) (.eqRefl (pairT a x))).eqTrans
        ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) (shiftedSum_zero q (a + m) x).eqSymm))
    · simp only [P, Fm.subst_eq, subst_shiftedSum, PTm.subst_add, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      let a' := Syn.shift a
      let m' := Syn.shift m
      let x' := Syn.shift x
      let j : PTm (n + 1) := var 0
      refine (congrAp2 (sumF (shiftedSumBody q)) (add_succ m' j) (.eqRefl (pairT a' x'))).eqTrans ?_
      refine (shiftedSum_succ q a' (m' + j) x').eqTrans ?_
      refine (congrAdd (Prf.hyp0 : (P :: Γ.map Fm.shift) ⊢[PRAAx] _)
        (congrInst2 q (add_assoc a' m' j).eqSymm (.eqRefl x'))).eqTrans ?_
      exact (add_assoc _ _ _).eqTrans (congrAdd (.eqRefl _) (shiftedSum_succ q (a' + m') j x').eqSymm)
  simpa only [P, Fm.subst_eq, subst_shiftedSum, PTm.subst_add, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using at_k

/-- **Single dyadic harmonic block lower bound (`rh_global.tex` line 226)**:
if `(2^t + j + 1) · q(2^t + j, x) ≥ D` for every `j < 2^t`, then
`D ≤ 2 · ∑_{j < 2^t} q(2^t + j, x)`. -/
theorem dyadic_block_lower (q : PTm 2) (t D x : PTm n)
    (hq : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pw two t)) ⟶
      le (Syn.shift D)
        ((Syn.shift (pw two t) + var 0 + one) * inst2 q (Syn.shift (pw two t) + var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le D (two * shiftedSum q (pw two t) (pw two t) x) := by
  let p2 := pw two t
  have hp2_pos : Γ ⊢[PRAAx] le one p2 := pw_one_le (by ipra_le! : Γ ⊢[PRAAx] le one two) t
  let scaledBody : PTm 2 := fstT (var 1) * inst2 (shiftedSumBody q) (var 0) (sndT (var 1))
  let parm := pairT (two * p2) (pairT p2 x)
  have hscaled_at : ∀ {m : ℕ} (Δ : List (Fm PTm m)) (k a y j : PTm m),
      Δ ⊢[PRAAx] inst2 scaledBody j (pairT k (pairT a y)) ≐ k * inst2 q (a + j) y := by
    intro m Δ k a y j
    rw [inst2]
    simp only [scaledBody, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hp : Δ ⊢[PRAAx] inst2 (shiftedSumBody q) j (sndT (pairT k (pairT a y))) ≐ inst2 q (a + j) y :=
      (congrInst2 (shiftedSumBody q) (.eqRefl j) (snd_pair k (pairT a y))).eqTrans
        (inst2_shiftedSumBody q a j y)
    exact congrMul (fst_pair k (pairT a y)) hp
  have hsum_lower : Γ ⊢[PRAAx] le (p2 * D) (ap2 (sumF scaledBody) p2 parm) := by
    refine uniform_bound_le_sum scaledBody (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift p2) :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift p2) := Prf.hyp0
    have hq_j := hq.allOpen.wk.impE hj
    have hbd : Δ ⊢[PRAAx] le (Syn.shift p2 + var 0 + one) (two * Syn.shift p2) := by
      have hle : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift p2) := hj
      ipra_le sl hle
    have hmul : Δ ⊢[PRAAx] le (Syn.shift D)
        ((two * Syn.shift p2) * inst2 q (Syn.shift p2 + var 0) (Syn.shift x)) :=
      le_trans hq_j (mul_le_mul_right _ hbd)
    have hat : Δ ⊢[PRAAx] Syn.shift parm ≐ pairT (two * Syn.shift p2) (pairT (Syn.shift p2) (Syn.shift x)) := by
      simp only [parm, Syn.shift, subst_pairT, PTm.subst_mul, subst_two']
      exact .eqRefl _
    have hbody := (congrInst2 scaledBody (.eqRefl (var 0)) hat).eqTrans
      (hscaled_at Δ (two * Syn.shift p2) (Syn.shift p2) (Syn.shift x) (var 0))
    exact le_congr (.eqRefl _) hbody.eqSymm hmul
  have hscale_eq : Γ ⊢[PRAAx]
      ap2 (sumF scaledBody) p2 parm ≐ (two * p2) * shiftedSum q p2 p2 x := by
    refine sum_scale_bounded scaledBody (shiftedSumBody q) p2 (two * p2) (pairT p2 x) parm
      (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift p2) :: Γ.map Fm.shift
    simp only [parm, Syn.shift, subst_pairT, PTm.subst_mul, subst_two']
    have hp1 : Δ ⊢[PRAAx] _ :=
      hscaled_at Δ (two * Syn.shift p2) (Syn.shift p2) (Syn.shift x) (var 0)
    have hp2 : Δ ⊢[PRAAx] _ :=
      congrMul (.eqRefl (two * Syn.shift p2)) (inst2_shiftedSumBody (Γ := Δ) q (Syn.shift p2) (var 0) (Syn.shift x))
    exact hp1.eqTrans hp2.eqSymm
  have hProd : Γ ⊢[PRAAx] le (p2 * D) (p2 * (two * shiftedSum q p2 p2 x)) :=
    le_congr (.eqRefl _)
      ((hscale_eq.eqTrans (congrMul (mul_comm two p2) (.eqRefl _))).eqTrans (mul_assoc p2 two _))
      hsum_lower
  exact Common.mul_cancel_le hp2_pos hProd

/-- **Multi-block dyadic harmonic lower bound (`rh_global.tex` line 226)**:
if `(h + 1) · q(h, x) ≥ D` across `B` dyadic blocks `[2^{t₀}, 2^{t₀ + B})`,
then `B · D ≤ 2 · ∑_{j < 2^{t₀ + B} ∸ 2^{t₀}} q(2^{t₀} + j, x)`. -/
theorem dyadic_blocks_lower (q : PTm 2) (t₀ B D x : PTm n)
    (hq : Γ ⊢[PRAAx] .all (le (Syn.shift (pw two t₀)) (var 0) ⟶
      lt (var 0) (Syn.shift (pw two (t₀ + B))) ⟶
      le (Syn.shift D) ((var 0 + one) * inst2 q (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (B * D)
      (two * shiftedSum q (pw two t₀) (monus (pw two (t₀ + B)) (pw two t₀)) x) := by
  let P : Fm PTm (n + 1) :=
    le (var 0 * Syn.shift D)
      (two * shiftedSum q (pw two (Syn.shift t₀))
        (monus (pw two (Syn.shift t₀ + var 0)) (pw two (Syn.shift t₀))) (Syn.shift x))
  have at_B : Γ ⊢[PRAAx] P.subst (Syn.inst B) := by
    refine qfIndUpTo B (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_mul, subst_shiftedSum, PTm.subst_monus, subst_ap2,
        PTm.subst_add, subst_two', ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (zero_mul D).eqSymm (.eqRefl _) (zero_le _)
    · simp only [P, subst_le, PTm.subst_mul, subst_shiftedSum, PTm.subst_monus, subst_ap2,
        PTm.subst_add, subst_two', ConciseIPRA.PTm.subst_zero, PTm.subst_succ,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let t0' := Syn.shift t₀
      let B' := Syn.shift B
      let D' := Syn.shift D
      let x' := Syn.shift x
      let p0' := pw two t0'
      let k : PTm (n + 1) := var 0
      let pk := pw two (t0' + k)
      let Δ := lt k B' :: P :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k B' := Prf.hyp0
      have ih : Δ ⊢[PRAAx] le (k * D') (two * shiftedSum q p0' (monus pk p0') x') :=
        Prf.hyp1
      have h12Δ : Δ ⊢[PRAAx] le one two := by ipra_le!
      have hp0k : Δ ⊢[PRAAx] le p0' pk :=
        pw_le_pw_exp h12Δ (by ipra_le!)
      have e_add : Δ ⊢[PRAAx] p0' + monus pk p0' ≐ pk :=
        (eq_add_of_le hp0k).eqSymm
      have e_succ : Δ ⊢[PRAAx] pw two (t0' + succ k) ≐ pk + pk := by
        have e1 : Δ ⊢[PRAAx] pw two (t0' + succ k) ≐ pw two (succ (t0' + k)) :=
          congrAp2 powF (add_succ t0' k) (.eqRefl two)
        have e2 := pw_succ (Γ := Δ) two (t0' + k)
        exact e1.eqTrans (e2.eqTrans (by ipra_ring))
      have e_monus : Δ ⊢[PRAAx] monus (pw two (t0' + succ k)) p0' ≐ monus pk p0' + pk := by
        have e3 : Δ ⊢[PRAAx] pw two (t0' + succ k) ≐ (monus pk p0' + pk) + p0' :=
          e_succ.eqTrans ((congrAdd e_add.eqSymm (.eqRefl pk)).eqTrans
            ((add_assoc _ _ _).eqTrans (add_comm _ _)))
        exact (congrMonus e3 (.eqRefl p0')).eqTrans (add_monus _ _)
      have hsum_split : Δ ⊢[PRAAx]
          shiftedSum q p0' (monus (pw two (t0' + succ k)) p0') x' ≐
            shiftedSum q p0' (monus pk p0') x' + shiftedSum q pk pk x' :=
        (congrAp2 (sumF (shiftedSumBody q)) e_monus (.eqRefl (pairT p0' x'))).eqTrans
          ((shiftedSum_add q p0' (monus pk p0') pk x').eqTrans
            (congrAdd (.eqRefl _) (congrAp2 (sumF (shiftedSumBody q)) (.eqRefl pk) (congrPairT e_add (.eqRefl x')))))
      have hblock : Δ ⊢[PRAAx] le D' (two * shiftedSum q pk pk x') := by
        refine dyadic_block_lower q (t0' + k) D' x' (.allI (.impI ?_))
        let Δ₂ := lt (var 0) (Syn.shift pk) :: Δ.map Fm.shift
        have hj : Δ₂ ⊢[PRAAx] lt (var 0) (Syn.shift pk) := Prf.hyp0
        have hq_Δ : Δ ⊢[PRAAx] _ := hq.shift.wk.wk
        have hq' : Δ₂ ⊢[PRAAx] _ := hq_Δ.shift.wk
        simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_le, subst_lt, subst_inst2,
          PTm.subst_add, PTm.subst_mul, subst_ap2, subst_one', subst_two', Syn.subst_var,
          Syn.up_zero, subst_up_shift'] at hq'
        have hidx := Prf.allE (Syn.shift pk + var 0) hq'
        simp only [Fm.subst_imp, subst_le, subst_lt, subst_inst2, subst_ap2, subst_two',
          PTm.subst_add, PTm.subst_mul, subst_one', Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift, shift_ap2, shift_add, shift_two] at hidx
        have hlo : Δ₂ ⊢[PRAAx] le (pw two (Syn.shift t0')) (Syn.shift pk + var 0) := by
          have hp0k_s : Δ.map Fm.shift ⊢[PRAAx] le (pw two (Syn.shift t0')) (Syn.shift pk) := by
            simpa only [p0', Fm.shift, Syn.shift, subst_le, subst_ap2, subst_two'] using hp0k.shift
          have hp0k' : Δ₂ ⊢[PRAAx] le (pw two (Syn.shift t0')) (Syn.shift pk) := hp0k_s.wk
          ipra_le sl hp0k' + 𝔞 (var 0 : PTm (n + 2))
        have hhi : Δ₂ ⊢[PRAAx] lt (Syn.shift pk + var 0) (pw two (Syn.shift t0' + Syn.shift B')) := by
          have hk_s : Δ.map Fm.shift ⊢[PRAAx] lt (Syn.shift k) (Syn.shift B') := by
            simpa only [Fm.shift, Syn.shift, subst_lt] using hk.shift
          have hk' : Δ₂ ⊢[PRAAx] lt (Syn.shift k) (Syn.shift B') := hk_s.wk
          have hexp : Δ₂ ⊢[PRAAx] le (succ (Syn.shift t0' + Syn.shift k)) (Syn.shift t0' + Syn.shift B') := by
            ipra_le sl hk'
          have h12_2 : Δ₂ ⊢[PRAAx] le one two := by ipra_le!
          have hpw := pw_le_pw_exp h12_2 hexp
          have e2 := pw_succ (Γ := Δ₂) two (Syn.shift t0' + Syn.shift k)
          have e_pk : Syn.shift pk = pw two (Syn.shift t0' + Syn.shift k) := by
            simp only [pk, shift_ap2, shift_add, shift_two]
          have hpw_le : Δ₂ ⊢[PRAAx] le (Syn.shift pk + Syn.shift pk)
              (pw two (Syn.shift t0' + Syn.shift B')) := by
            rw [e_pk]
            have e2_dbl : Δ₂ ⊢[PRAAx] pw two (Syn.shift t0' + Syn.shift k) * two ≐
                pw two (Syn.shift t0' + Syn.shift k) + pw two (Syn.shift t0' + Syn.shift k) := by
              ipra_ring
            exact le_congr (e2.eqTrans e2_dbl) (.eqRefl _) hpw
          have hlt2 : Δ₂ ⊢[PRAAx] lt (Syn.shift pk + var 0) (Syn.shift pk + Syn.shift pk) := by
            ipra_le sl hj
          exact lt_of_lt_of_le hlt2 hpw_le
        exact (hidx.impE hlo).impE hhi
      exact le_congr (succ_mul k D').eqSymm ((congrMul (.eqRefl two) hsum_split).eqTrans (mul_add _ _ _)).eqSymm
        (add_le_add₂ ih hblock)
  simpa only [P, subst_le, PTm.subst_mul, subst_shiftedSum, PTm.subst_monus, subst_ap2,
    PTm.subst_add, subst_two', ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using at_B

#print axioms nondecreasing_le
#print axioms plateauStart_le
#print axioms plateauStart_eq_top
#print axioms plateauStart_minimal
#print axioms plateauStart_le_of_eq
#print axioms plateauStart_lt_before
#print axioms potential_strict_drop_of_top_drop
#print axioms potential_strict_drop_of_active
#print axioms potential_le_of_passive
#print axioms potential_le_of_pointwise_le
#print axioms sum_lt_of_le_and_lt
#print axioms total_potential_strict_drop
#print axioms shiftedSum_add
#print axioms dyadic_block_lower
#print axioms dyadic_blocks_lower

end LeanProofs.IPRA.Foundations.TwoPrecisionDescent

