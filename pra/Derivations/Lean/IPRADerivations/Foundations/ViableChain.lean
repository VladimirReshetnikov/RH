import IPRADerivations.Foundations.BackwardViability

/-!
# The certified finite chain (`ipra_evidence_framework`, "certified finite chain")

Packet: `foundations/ipra_evidence_framework`, theorem "PR backward viability and certified
finite chain", second part: if the start candidate is viable for the whole horizon, a
verified chain of length `h + 1` is produced.

For a finite compatibility instance `I` (`Foundations/BackwardViability`) and a start
candidate `s(p)`, the chain is the primitive recursion

`c(0) = s(p)`, `c(t + 1) = nxt(h ∸ (t + 1), c(t))`

(`chain_zero`, `chain_succ`), where `nxt` is the selected successor (bounded search). The
chain is a term in `t`, so no coded sequence is needed. If `s(p) < B(0, p)` and
`V(h, s(p)) = 1` (the start is viable with `h` levels remaining), then:

* `chain_inv`: for every `t ≤ h`, `c(t) < B(t)` and `V(h ∸ t, c(t)) = 1`;
* `chain_local`: for every `t ≤ h`, `G(t, c(t)) ≠ 0`;
* `chain_edge`: for every `t < h`, `T(t, c(t), c(t + 1)) ≠ 0`.

So `c(0), …, c(h)` is an admissible chain. The induction is on the quantifier-free formula
`t ≤ h → c(t) < B(t) ∧ V(h ∸ t, c(t)) = 1`; each step is `V_unfold`.

Theorem "Constraint refinement under stronger evidence": if every test passed for `I'` is
passed for `I` (`Refines`), the chain certified by `I'` passes the tests of `I`
(`refinement_local`, `refinement_edge`). This does not give viability for `I` in the sense
of its own rows; it transfers the certified chain, as the packet states.

`monus_succ_sub`, `monus_sub`, `succ_monus`: for `t < h`, `h ∸ ((h ∸ (t + 1)) + 1) = t`,
`h ∸ (h ∸ (t + 1)) = t + 1` and `(h ∸ (t + 1)) + 1 = h ∸ t`.
-/

namespace LeanProofs.IPRA.Foundations.ViableChain

open_ipra exports
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.BackwardViability
open LeanProofs.IPRA.Foundations.BackwardViability.Instance
open LeanProofs.IPRA.Foundations.BoundedReflection (sg_cases one_ne_zero)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-! ## Truncated subtraction below the horizon -/

/-- `(h ∸ (t + 1)) + 1 = h ∸ t` for `t < h`. -/
theorem succ_monus {t h : PTm k} (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] succ (monus h (succ t)) ≐ monus h t :=
  (Common.monus_succ_of_lt ht).eqSymm

/-- `h ∸ (h ∸ (t + 1)) = t + 1` for `t < h`. -/
theorem monus_sub {t h : PTm k} (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] monus h (monus h (succ t)) ≐ succ t :=
  Common.monus_monus_of_le ht

/-- `h ∸ ((h ∸ (t + 1)) + 1) = t` for `t < h`. -/
theorem monus_succ_sub {t h : PTm k} (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] monus h (succ (monus h (succ t))) ≐ t :=
  (congrMonus (.eqRefl _) (succ_monus ht)).eqTrans
    (Common.monus_monus_of_le (le_trans (le_succ_self t) ht))

/-! ## Congruence of the instance terms -/

section Congr

variable (I : Instance)

theorem g_congr {i i' a p : PTm k} (h : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] I.g i a p ≐ I.g i' a p :=
  Prf.eqCongr I.G fun l => by fin_cases l <;> first | exact h | exact .eqRefl _

theorem t_congr {i i' a b p : PTm k} (h : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] I.t i a b p ≐ I.t i' a b p :=
  Prf.eqCongr I.T fun l => by fin_cases l <;> first | exact h | exact .eqRefl _

theorem bd_congr {i i' p : PTm k} (h : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] I.bd i p ≐ I.bd i' p :=
  Prf.eqCongr I.B fun l => by fin_cases l <;> first | exact h | exact .eqRefl _

theorem V_congr {j j' a a' p : PTm k} (hj : Γ ⊢[PRAAx] j ≐ j') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] I.V j a p ≐ I.V j' a' p :=
  congrAp2 remF (congrAp2 quoF (congrAp2 (rec2 I.base I.step) hj (.eqRefl p))
    (congrPw (.eqRefl _) ha)) (.eqRefl _)

end Congr

/-! ## The chain -/

section Chain

variable (I : Instance) (s : PTm 1)

/-- The start candidate `s(p)`. -/
def start (p : PTm k) : PTm k := Syn.subst ![p] s

@[simp] theorem subst_start {m : ℕ} (σ : Fin k → PTm m) (p : PTm k) :
    Syn.subst σ (start s p) = start s (Syn.subst σ p) := by
  simp only [start, Syn.subst_subst]; congr 1; funext j; fin_cases j; rfl

@[simp] theorem subst_nxt {m : ℕ} (σ : Fin k → PTm m) (j a p : PTm k) :
    Syn.subst σ (I.nxt j a p) = I.nxt (Syn.subst σ j) (Syn.subst σ a) (Syn.subst σ p) := by simp [Instance.nxt, Instance.row]

@[simp] theorem subst_V {m : ℕ} (σ : Fin k → PTm m) (j a p : PTm k) :
    Syn.subst σ (I.V j a p) = I.V (Syn.subst σ j) (Syn.subst σ a) (Syn.subst σ p) := by simp [Instance.V, Instance.row]

/-- The step of the chain; variables `0 = t`, `1 = c(t)`, `2 = p`. -/
def chainStep : PTm 3 := I.nxt (monus (I.h (var 2)) (succ (var 0))) (var 1) (var 2)

/-- The chain `c(t)`. -/
def chain (t p : PTm k) : PTm k := ap2 (rec2 s (chainStep I)) t p

@[simp] theorem subst_chain {m : ℕ} (σ : Fin k → PTm m) (t p : PTm k) :
    Syn.subst σ (chain I s t p) = chain I s (Syn.subst σ t) (Syn.subst σ p) := by simp [chain]

theorem chain_zero (p : PTm k) : Γ ⊢[PRAAx] chain I s zero p ≐ start s p :=
  rec2_zero (Γ := Γ) s (chainStep I) p

theorem chain_succ (t p : PTm k) :
    Γ ⊢[PRAAx] chain I s (succ t) p ≐ I.nxt (monus (I.h p) (succ t)) (chain I s t p) p := by
  have e : Syn.subst ![t, ap2 (rec2 s (chainStep I)) t p, p] (chainStep I) =
      I.nxt (monus (I.h p) (succ t)) (chain I s t p) p := by
    ipra_ind_simp [chainStep, subst_nxt, Instance.subst_h]; rfl
  simpa only [chain, e] using rec2_succ (Γ := Γ) s (chainStep I) t p

/-- One step of the chain at time `t < h`: from `c(t) < B(t)` and `V(h ∸ t, c(t)) = 1`, the
local test at `t`, the edge test, and the invariant at `t + 1`. -/
theorem chain_step {t p : PTm k} (ht : Γ ⊢[PRAAx] lt t (I.h p))
    (hb : Γ ⊢[PRAAx] lt (chain I s t p) (I.bd t p))
    (hv : Γ ⊢[PRAAx] I.V (monus (I.h p) t) (chain I s t p) p ≐ one) :
    Γ ⊢[PRAAx] neg (I.g t (chain I s t p) p ≐ zero) ⋏
      (neg (I.t t (chain I s t p) (chain I s (succ t) p) p ≐ zero) ⋏
        (lt (chain I s (succ t) p) (I.bd (succ t) p) ⋏
          (I.V (monus (I.h p) (succ t)) (chain I s (succ t) p) p ≐ one))) :=
  let a₁ := monus_succ_sub ht
  let cs := chain_succ (Γ := Γ) I s t p
  let u := V_unfold I (lt_congr (.eqRefl _) (bd_congr I a₁.eqSymm) hb) ((V_congr I (succ_monus ht) (.eqRefl _)).eqTrans hv)
  .andI (.impI (.impE u.andE₁.wk ((g_congr I a₁.wk).eqTrans Prf.hyp0)))
    (.andI (.impI (.impE u.andE₂.andE₂.andE₁.wk ((t_congr I a₁.wk).eqTrans
      ((Prf.eqCongr I.T fun l => by fin_cases l <;> (try exact .eqRefl _); exact cs.wk.eqSymm).eqTrans Prf.hyp0))))
      (.andI (lt_congr cs.eqSymm (bd_congr I (monus_sub ht)) u.andE₂.andE₁)
        ((V_congr I (.eqRefl _) cs).eqTrans u.andE₂.andE₂.andE₂)))

/-- Variables: `0 = t`, `1 = p`. -/
private def invF (I : Instance) (s : PTm 1) : Fm PTm 2 :=
  (lt (start s (var 1)) (I.bd zero (var 1)) ⋏ (I.V (I.h (var 1)) (start s (var 1)) (var 1) ≐ one)) ⟶
    le (var 0) (I.h (var 1)) ⟶
      (lt (chain I s (var 0) (var 1)) (I.bd (var 0) (var 1)) ⋏
        (I.V (monus (I.h (var 1)) (var 0)) (chain I s (var 0) (var 1)) (var 1) ≐ one))

private theorem inv₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] invF I s := by
  ipra_ind (⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩) [invF, subst_lt, subst_le, subst_start, subst_V,
      subst_chain, Instance.subst_bd, Instance.subst_h]
  · exact .impI (.impI (.andI (lt_congr (chain_zero I s _).eqSymm (.eqRefl _) Prf.hyp1.andE₁)
      ((V_congr I (monus_zero _) (chain_zero I s _)).eqTrans Prf.hyp1.andE₂)))
  · refine .impI (.impI ?_)
    have r := Prf.impE (Prf.impE (Prf.hyp0 : [invF I s] ⊢[PRAAx] invF I s).wk.wk Prf.hyp1) (le_trans (le_succ_self _) Prf.hyp0)
    exact (chain_step I s Prf.hyp0 r.andE₁ r.andE₂).andE₂.andE₂

variable {I s}

/-- The invariant of the chain: for `t ≤ h`, `c(t) < B(t)` and `V(h ∸ t, c(t)) = 1`. -/
theorem chain_inv {t p : PTm k} (hs : Γ ⊢[PRAAx] lt (start s p) (I.bd zero p))
    (hv : Γ ⊢[PRAAx] I.V (I.h p) (start s p) p ≐ one) (ht : Γ ⊢[PRAAx] le t (I.h p)) :
    Γ ⊢[PRAAx] lt (chain I s t p) (I.bd t p) ⋏
      (I.V (monus (I.h p) t) (chain I s t p) p ≐ one) := by
  have i := inst (Γ := Γ) (inv₀ I s) (![t, p] : Fin 2 → PTm k); simp [invF] at i
  exact .impE (.impE i (.andI hs hv)) ht

/-- The edge tests along the chain: `T(t, c(t), c(t + 1)) ≠ 0` for `t < h`. -/
theorem chain_edge {t p : PTm k} (hs : Γ ⊢[PRAAx] lt (start s p) (I.bd zero p))
    (hv : Γ ⊢[PRAAx] I.V (I.h p) (start s p) p ≐ one) (ht : Γ ⊢[PRAAx] lt t (I.h p)) :
    Γ ⊢[PRAAx] neg (I.t t (chain I s t p) (chain I s (succ t) p) p ≐ zero) :=
  let r := chain_inv hs hv (le_trans (le_succ_self t) ht)
  (chain_step I s ht r.andE₁ r.andE₂).andE₂.andE₁

/-- The local tests along the chain: `G(t, c(t)) ≠ 0` for `t ≤ h`. -/
theorem chain_local {t p : PTm k} (hs : Γ ⊢[PRAAx] lt (start s p) (I.bd zero p))
    (hv : Γ ⊢[PRAAx] I.V (I.h p) (start s p) p ≐ one) (ht : Γ ⊢[PRAAx] le t (I.h p)) :
    Γ ⊢[PRAAx] neg (I.g t (chain I s t p) p ≐ zero) :=
  let r := chain_inv hs hv ht
  .orE (lt_or_eq_of_le ht) (chain_step I s Prf.hyp0 r.andE₁.wk r.andE₂.wk).andE₁
    (let hth : ((t ≐ I.h p) :: Γ) ⊢[PRAAx] t ≐ I.h p := Prf.hyp0
    .impI (one_ne_zero _ (((V_zero I (lt_congr (.eqRefl _) (bd_congr I hth) r.andE₁.wk)).eqSymm.eqTrans
      ((V_congr I ((congrMonus (.eqRefl _) hth).eqTrans (le_refl (I.h p))).eqSymm (.eqRefl _)).eqTrans r.andE₂.wk)).wk.eqSymm.eqTrans
      (sg_of_zero ((g_congr I hth.wk.eqSymm).eqTrans Prf.hyp0)))))

end Chain

/-! ## Refinement under stronger evidence -/

/-- `I'` is stronger evidence than `I`: every local test and every edge test passed for `I'`
is passed for `I` (the Boolean inequalities `G' ≤ G`, `T' ≤ T`). -/
structure Refines (I' I : Instance) : Prop where
  g_mono : ∀ {k : ℕ} {Γ : List (Fm PTm k)} {i a p : PTm k},
    (Γ ⊢[PRAAx] neg (I'.g i a p ≐ zero)) → (Γ ⊢[PRAAx] neg (I.g i a p ≐ zero))
  t_mono : ∀ {k : ℕ} {Γ : List (Fm PTm k)} {i a b p : PTm k},
    (Γ ⊢[PRAAx] neg (I'.t i a b p ≐ zero)) → (Γ ⊢[PRAAx] neg (I.t i a b p ≐ zero))

section Refinement

variable {I' I : Instance} {s : PTm 1}

/-- The chain certified by the stronger evidence passes the local tests of the weaker. -/
theorem refinement_local (R : Refines I' I) {t p : PTm k}
    (hs : Γ ⊢[PRAAx] lt (start s p) (I'.bd zero p))
    (hv : Γ ⊢[PRAAx] I'.V (I'.h p) (start s p) p ≐ one) (ht : Γ ⊢[PRAAx] le t (I'.h p)) :
    Γ ⊢[PRAAx] neg (I.g t (chain I' s t p) p ≐ zero) :=
  R.g_mono (chain_local hs hv ht)

/-- The chain certified by the stronger evidence passes the edge tests of the weaker. -/
theorem refinement_edge (R : Refines I' I) {t p : PTm k}
    (hs : Γ ⊢[PRAAx] lt (start s p) (I'.bd zero p))
    (hv : Γ ⊢[PRAAx] I'.V (I'.h p) (start s p) p ≐ one) (ht : Γ ⊢[PRAAx] lt t (I'.h p)) :
    Γ ⊢[PRAAx] neg (I.t t (chain I' s t p) (chain I' s (succ t) p) p ≐ zero) :=
  R.t_mono (chain_edge hs hv ht)

end Refinement

end LeanProofs.IPRA.Foundations.ViableChain
