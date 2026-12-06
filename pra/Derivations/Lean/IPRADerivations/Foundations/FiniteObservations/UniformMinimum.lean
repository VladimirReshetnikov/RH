import IPRADerivations.Foundations.FiniteObservations.MetricKernel
import IPRADerivations.Core.BinderTactics

/-! Imported from the packet `foundations/finite_observations_ipra_2026-11-20`, `lean/UniformMinimum.lean`: the namespace is placed under `LeanProofs.IPRA.Foundations` and the `#print axioms` lines are dropped (the library audits axioms in `Checks/Axioms.lean`). -/

/-! One-sided minimum transfer with object-variable horizons. For fixed
numerical score programs f and g, the sentence quantifies over both last
indices, the two data parameters, and the allowed error. A match is opened
locally by existential elimination. No selector for the covering map is used. -/
namespace LeanProofs.IPRA.Foundations.FiniteObservations.UniformMinimum
open_ipra exports
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One scan step carries the smaller of the previous value and the new score. -/
def minStep (f : PR 2) : PTm 3 := meet (var 1) (ap2 f (succ (var 0)) (var 2))
abbrev minF (f : PR 2) := rec2 (ap2 f zero (var 0)) (minStep f)
/-- The minimum over 0,...,K of f(i,x). -/
abbrev Mn (f : PR 2) (K x : PTm n) := ap2 (minF f) K x

theorem min_zero (f : PR 2) (x : PTm n) :
    Γ ⊢[PRAAx] Mn f zero x ≐ ap2 f zero x := by
  simpa using rec2_zero (Γ := Γ) (ap2 f zero (var 0)) (minStep f) x

theorem min_succ (f : PR 2) (K x : PTm n) :
    Γ ⊢[PRAAx] Mn f (succ K) x ≐ meet (Mn f K x) (ap2 f (succ K) x) := by
  simpa [Mn, minF, minStep, meet] using rec2_succ (Γ := Γ) (ap2 f zero (var 0)) (minStep f) K x

/-- Fix the candidate i before induction on the prefix endpoint. -/
theorem min_le (f : PR 2) (K x i : PTm n) (hi : Γ ⊢[PRAAx] le i K) :
    Γ ⊢[PRAAx] le (Mn f K x) (ap2 f i x) := by
  refine Prf.impE ?_ hi
  ipra_qfind_at K with (le (Syn.shift i) (var 0) ⟶
      le (Mn f (var 0) (Syn.shift x)) (ap2 f (Syn.shift i) (Syn.shift x))) (⟨trivial, trivial⟩)
  · ipra_enter [h0]
    exact le_congr (min_zero f x).eqSymm
      (congrAp2 f (le_antisymm h0 (zero_le _)).eqSymm (.eqRefl _)) (le_refl _)
  · refine step1_of_all ?_
    ipra_enter [ih, hab]
    refine le_congr (min_succ f _ _).eqSymm (.eqRefl _) (.orE (lt_or_eq_of_le hab) ?_ ?_)
    · ipra_branch hlt with [ih]
      exact le_trans (meet_le_left _ _) (Prf.impE ih ((succ_monus_succ _ _).eqSymm.eqTrans hlt))
    · ipra_branch heq
      exact le_congr (.eqRefl _) (congrAp2 f heq.eqSymm (.eqRefl _)) (meet_le_right _ _)

def Lower (f : PR 2) (H x z e : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift H) ⟶ le (Syn.shift z) (ap2 f (var 0) (Syn.shift x) + Syn.shift e))

theorem lower_at (f : PR 2) (H x z e j : PTm n) (h : Γ ⊢[PRAAx] Lower f H x z e)
    (hj : Γ ⊢[PRAAx] le j H) : Γ ⊢[PRAAx] le z (ap2 f j x + e) := by
  ipra_elim h at j with [hj] using [Lower]

theorem subst_lower {m : ℕ} (σ : Fin n → PTm m) (f : PR 2) (H x z e : PTm n) :
    (Lower f H x z e).subst σ = Lower f (Syn.subst σ H) (Syn.subst σ x) (Syn.subst σ z) (Syn.subst σ e) := by
  simp only [Lower, Fm.subst_all, Fm.subst_imp, subst_le, subst_ap2, PTm.subst_add,
    Syn.subst_shift, Syn.shift_subst, Syn.up_succ, Syn.subst_var, Syn.up_zero]

/-- The horizon H is frozen. The induction matrix is the quantifier-free
implication j ≤ H → z ≤ Mn(f,j,x) + e, with the quantified premise external
to the induction formula. -/
theorem lower_fold (f : PR 2) (H x z e : PTm n) (h : Γ ⊢[PRAAx] Lower f H x z e) :
    Γ ⊢[PRAAx] le z (Mn f H x + e) := by
  refine Prf.impE ?_ (le_refl H)
  ipra_qfind_at H with (le (var 0) (Syn.shift H) ⟶
      le (Syn.shift z) (Mn f (var 0) (Syn.shift x) + Syn.shift e)) (⟨trivial, trivial⟩)
  · ipra_enter [h0] with [h]
    exact le_congr (.eqRefl _) (congrAdd (min_zero f x).eqSymm (.eqRefl _)) (lower_at f H x z e zero h h0)
  · refine step1_of_all ?_
    ipra_enter [ih, hH] with [h] using [subst_lower]
    have lo := Prf.impE ih (le_trans (le_succ_self _) hH)
    have hi := lower_at f _ _ _ _ (succ (var 0)) h hH
    refine le_congr (.eqRefl _) (congrAdd (min_succ f _ _).eqSymm (.eqRefl _))
      (.orE (le_total _ _)
        (le_congr (.eqRefl _) (congrAdd (meet_left Prf.hyp0).eqSymm (.eqRefl _)) lo.wk)
        (le_congr (.eqRefl _) (congrAdd (meet_right Prf.hyp0).eqSymm (.eqRefl _)) hi.wk))

/-- An index i ≤ K whose score f(i,x) is at most z. -/
def someBelow (f : PR 2) (K x z : PTm n) : Fm PTm n :=
  .ex (le (var 0) (Syn.shift K) ⋏
    le (ap2 f (var 0) (Syn.shift x)) (Syn.shift z))

/-- Seal an attained upper cut into a numerical inequality. -/
theorem minimum_below (f : PR 2) (K x z : PTm n)
    (h : Γ ⊢[PRAAx] someBelow f K x z) :
    Γ ⊢[PRAAx] le (Mn f K x) z := by
  refine .exE h ?_
  simpa [Fm.shift, Syn.shift] using
    le_trans (min_le f (Syn.shift K) (Syn.shift x) (var 0) (.andE₁ Prf.hyp0)) (.andE₂ Prf.hyp0)

/-- For every j ≤ H, some i ≤ K satisfies f(i,x) ≤ g(j,y) + error. -/
def covers (f g : PR 2) (K H x y error : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift H) ⟶
    someBelow f (Syn.shift K) (Syn.shift x)
      (ap2 g (var 0) (Syn.shift y) + Syn.shift error))

theorem transfer (f g : PR 2) (K H x y error : PTm n)
    (cover : Γ ⊢[PRAAx] covers f g K H x y error) :
    Γ ⊢[PRAAx] le (Mn f K x) (Mn g H y + error) := by
  refine lower_fold g H y (Mn f K x) error (.allI (.impI ?_))
  simpa [Syn.shift] using minimum_below f (Syn.shift K) (Syn.shift x) _ (Prf.impE cover.allOpen.wk Prf.hyp0)

/-- Variable slots 0 through 4 are K,H,x,y,error. -/
def sentenceBody (f g : PR 2) : Fm PTm 5 :=
  covers f g (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
    le (Mn f (var 0) (var 2)) (Mn g (var 1) (var 3) + var 4)

/-- The full closed arithmetic sentence, schematic only in the two programs. -/
theorem transfer_closed (f g : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5 (sentenceBody f g) :=
  closeUniv 5 (.impI (transfer f g _ _ _ _ _ Prf.hyp0))

/-- Two directed covers give both additive inequalities under one closure. -/
def symmetricBody (f g : PR 2) : Fm PTm 5 :=
  let K := var 0
  let H := var 1
  let x := var 2
  let y := var 3
  let e := var 4
  (covers f g K H x y e ⋏ covers g f H K y x e) ⟶
    (le (Mn f K x) (Mn g H y + e) ⋏ le (Mn g H y) (Mn f K x + e))

theorem symmetric_closed (f g : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5 (symmetricBody f g) :=
  closeUniv 5 (.impI (.andI (transfer f g _ _ _ _ _ (.andE₁ Prf.hyp0))
    (transfer g f _ _ _ _ _ (.andE₂ Prf.hyp0))))


end LeanProofs.IPRA.Foundations.FiniteObservations.UniformMinimum
