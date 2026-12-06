import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelReductionCode
import IPRADerivations.Core.ClockedDescent
import IPRADerivations.Core.BinderTactics

/-! Bounded Gauss reduction with a checked primitive-recursive clock. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReduction

open_ipra
open LeanProofs.IPRA.ClockedDescent (orb orb_succ orb_zero subst_orb)
open PrincipalLevelPositiveForm (initial initial_form trailingNat)
open PrincipalLevelReductionCode (flag flag_pack initialWord leading_pack next next_center next_exchange next_stopped pack
  reducedAt reduced_pack subst_flag subst_initialWord subst_leading subst_next subst_reducedAt subst_validAt unpack validAt valid_pack)
open PrincipalLevelReductionStep (State center exchange reduced valid valid_center valid_exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def progress (D p i z : PTm n) : Fm PTm n :=
  validAt D p z ⋏ (((flag z ≐ one) ⋏ reducedAt z) ⋎ ((flag z ≐ zero) ⋏ le ((unpack z).a+i) p))

@[simp] private theorem subst_progress {k : ℕ} (σ : Fin n → PTm k) (D p i z : PTm n) :
    (progress D p i z).subst σ = progress (Syn.subst σ D) (Syn.subst σ p) (Syn.subst σ i) (Syn.subst σ z) := by
  simp only [progress, Fm.subst_and, Fm.subst_or, Fm.subst_eq, subst_flag, subst_validAt, subst_reducedAt,
    PTm.subst_succ, PTm.subst_zero, subst_le, PTm.subst_add, subst_leading]

private theorem progress_congr (D p i : PTm n) {x y : PTm n} (he : Γ ⊢[PRAAx] x ≐ y)
    (h : Γ ⊢[PRAAx] progress D p i x) : Γ ⊢[PRAAx] progress D p i y := by
  ipra_eqSubst (progress (Syn.shift D) (Syn.shift p) (Syn.shift i) (var 0)) using he, h [subst_progress]

/-- A running state has spent one unit of its leading coefficient
per step. A marked state already holds the reduced form. -/
private theorem progress_step (D p i w : PTm n) (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] progress D p i w) :
    Γ ⊢[PRAAx] progress D p (succ i) (next w) := by
  let s := unpack w
  let t := center s
  let C := trailingNat t.form
  have validWord := h.andE₁
  refine .orE h.andE₂ ?_ ?_
  · let Δ := ((flag w ≐ one) ⋏ reducedAt w)::Γ
    have marked : Δ ⊢[PRAAx] (flag w ≐ one) ⋏ reducedAt w := Prf.hyp0
    exact progress_congr D p (succ i) (next_stopped w marked.andE₁).eqSymm
      (.andI validWord.wk (.orI₁ marked))
  · let Δ := ((flag w ≐ zero) ⋏ le (s.a+i) p)::Γ
    have running : Δ ⊢[PRAAx] (flag w ≐ zero) ⋏ le (s.a+i) p := Prf.hyp0
    refine .orE (lt_or_le C s.a) ?_ ?_
    · let E := lt C s.a::Δ
      have hC : E ⊢[PRAAx] lt C s.a := Prf.hyp0
      let b := exchange s
      have e := next_exchange w running.andE₁.wk hC
      have vb := valid_exchange (Γ := E) D p s hD.wk.wk validWord.wk.wk
      have stepCost : E ⊢[PRAAx] succ C+i ≐ b.a+succ i :=
        (succ_add C i).eqTrans (add_succ C i).eqSymm
      have decrease : E ⊢[PRAAx] le (b.a+succ i) p := le_trans
        (le_congr stepCost (.eqRefl _) (add_le_add_right i hC)) running.andE₂.wk
      have packed : E ⊢[PRAAx] le ((unpack (pack zero b)).a+succ i) p :=
        le_congr (congrAdd (leading_pack zero b).eqSymm (.eqRefl _)) (.eqRefl _) decrease
      exact progress_congr D p (succ i) e.eqSymm
        (.andI (valid_pack D p zero b vb) (.orI₂ (.andI (flag_pack zero b) packed)))
    · let E := le s.a C::Δ
      have enough : E ⊢[PRAAx] le s.a C := Prf.hyp0
      have e := next_center w running.andE₁.wk enough
      have centered := valid_center (Γ := E) D p s validWord.wk.wk
      have isReduced : E ⊢[PRAAx] reduced t :=
        .andI centered.andE₂.andE₁ (.andI centered.andE₂.andE₂ enough)
      exact progress_congr D p (succ i) e.eqSymm
        (.andI (valid_pack D p one t centered.andE₁) (.orI₁ (.andI (flag_pack one t) (reduced_pack one t isReduced))))

def orbit (i w : PTm n) : PTm n := orb (next (var 0 : PTm 1)) i w

@[simp] theorem subst_orbit {k : ℕ} (σ : Fin n → PTm k) (i w : PTm n) :
    Syn.subst σ (orbit i w) = orbit (Syn.subst σ i) (Syn.subst σ w) := by simp only [orbit, subst_orb]

private theorem orbit_next (i w : PTm n) : Γ ⊢[PRAAx] orbit (succ i) w ≐ next (orbit i w) := by
  simpa only [orbit, inst1, subst_next, Syn.subst_var, Matrix.cons_val_zero] using
    (orb_succ (Γ := Γ) (D := next (var 0 : PTm 1)) i w)

/-- Run at most the original leading coefficient many steps. -/
def reduce (p w : PTm n) : PTm n := orbit p w

private theorem reduce_correct (D p w : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] progress D p zero w) :
    Γ ⊢[PRAAx] validAt D p (reduce p w) ⋏ reducedAt (reduce p w) := by
  let I : Fm PTm (n+1) := progress (Syn.shift D) (Syn.shift p) (var 0) (orbit (var 0) (Syn.shift w))
  have hQF : I.QF := by
    simp [I, progress, validAt, reducedAt, valid, reduced, PrincipalLevelQuadraticForm.discriminant, ZT.eq, zle, le, Fm.QF]
  have steps : Γ ⊢[PRAAx] progress D p p (orbit p w) := by
    ipra_qfind_upto p with I (hQF) [I]
    · exact progress_congr D p zero (orb_zero (D := next (var 0 : PTm 1)) w).eqSymm h
    · ipra_step [ih, _hlt] with [hD] using [I]
      exact progress_congr _ _ _ (orbit_next _ _).eqSymm (progress_step _ _ _ _ hD ih)
  refine .andI steps.andE₁ (.orE steps.andE₂ ?_ ?_)
  · exact Prf.hyp0.andE₂
  · let z := orbit p w
    let Δ := ((flag z ≐ zero) ⋏ le ((unpack z).a+p) p)::Γ
    have running : Δ ⊢[PRAAx] le ((unpack z).a+p) p := Prf.hyp0.andE₂
    have hA : Δ ⊢[PRAAx] le one (unpack z).a := steps.andE₁.andE₁.wk
    exact lt_irrefl p _ (le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right p hA)) running)

/-- Compute the reduced form and transformed coordinates for a root
of the original principal-prime congruence. -/
def reducePrime (D p m : PTm n) : PTm n :=
  reduce p (initialWord D p m)

@[simp] theorem subst_reducePrime {k : ℕ} (σ : Fin n → PTm k) (D p m : PTm n) :
    Syn.subst σ (reducePrime D p m) = reducePrime (Syn.subst σ D) (Syn.subst σ p) (Syn.subst σ m) := by
  simp only [reducePrime, reduce, subst_orbit, subst_initialWord]

theorem reduce_prime_correct (D p m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one p)
    (root : Γ ⊢[PRAAx] dvd p (D+m*(m+one))) :
    let s := unpack (reducePrime D p m)
    Γ ⊢[PRAAx] valid D p s ⋏ reduced s := by
  intro s
  let initialState : State n := ⟨p, initial D p m, ZT.natLit 1, ZT.natLit 0⟩
  let w := pack zero initialState
  have data := initial_form D p m hD hp root
  have initialValid : Γ ⊢[PRAAx] valid D p initialState :=
    .andI hp (.andI (.eqRefl _) (.andI data.andE₁ data.andE₂.andE₁))
  have budget : Γ ⊢[PRAAx] le ((unpack w).a+zero) p :=
    le_congr ((congrAdd (leading_pack zero initialState) (.eqRefl zero)).eqTrans (add_zero p)).eqSymm
      (.eqRefl _) (le_refl p)
  exact reduce_correct D p w hD (.andI (valid_pack D p zero initialState initialValid)
    (.orI₂ (.andI (flag_pack zero initialState) budget)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReduction
