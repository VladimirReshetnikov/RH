import IPRADerivations.Foundations.FiniteSetCategory
import IPRADerivations.Foundations.FiniteGluing
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-!
# Binary coproducts in the table category of finite sets (`ipra_categorical_methods`, Section 4)

Packet: `foundations/ipra_categorical_methods`, Subsection "The category of finite sets has
exponentials in iPRA": "the coproduct is `[n + m]`. ... The coproduct mediator is the table
obtained by concatenating its two input tables; its two equations and uniqueness are equally
direct."

In the presentation `finSet` of `Foundations/FiniteSetCategory`:

* `inlc n m`, `inrc n m`: the codes of the injections `[n] → [n + m]` (`x ↦ x`) and
  `[m] → [n + m]` (`x ↦ n + x`); `copairc n m c f g`: the code of the concatenated table
  `x ↦ f(x)` for `x < n`, `x ↦ g(x ∸ n)` for `x ≥ n`;
* `inl_hom`, `inr_hom`, `copair_hom`: they are arrows;
* `copair_inl`: `[f, g] ∘ inl = f`; `copair_inr`: `[f, g] ∘ inr = g`;
* `copair_unique`: `[h ∘ inl, h ∘ inr] = h` for every arrow `h : [n + m] → [c]`.

Equalities are equalities of codes, obtained entrywise (`inl_ev`, `inr_ev`, `cp_ev_lt`,
`cp_ev_ge`) with `code_congr` and `curry_ev`. The case distinction `x < n` or `n ≤ x` is the
decidable comparison of natural numbers; in the table it is the bit `sg (n ∸ x)`.
-/

namespace LeanProofs.IPRA.Foundations.FiniteSetCoproducts

open_ipra exports
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.Foundations.FiniteSetExponential
open LeanProofs.IPRA.Foundations.FiniteSetCategory
open LeanProofs.IPRA.Foundations.PresentedCategory

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-! ## Arithmetic of the two halves -/

/-- `n + m ≥ 1` for `n ≥ 1`. -/
theorem add_pos {n m : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n)) :
    Γ ⊢[PRAAx] n + m ≐ succ (pred (n + m)) :=
  pos_of_eq_succ (c := pred n + m) (by ipra_lc natEq hn)

/-- `x < n` gives `x < n + m`. -/
theorem lt_add_right {x n m : PTm k} (h : Γ ⊢[PRAAx] lt x n) : Γ ⊢[PRAAx] lt x (n + m) :=
  le_trans h (le_add_right n m)

/-- `x < m` gives `n + x < n + m`. -/
theorem add_lt_add {x n m : PTm k} (h : Γ ⊢[PRAAx] lt x m) : Γ ⊢[PRAAx] lt (n + x) (n + m) := by
  ipra_le! with [h]

/-- `(n + t) ∸ n = t`. -/
theorem add_monus_left (n t : PTm k) : Γ ⊢[PRAAx] monus (n + t) n ≐ t := by
  ipra_lc -natEq (eq_add_of_le (le_add_right (Γ := Γ) n t))

/-- `n + (x ∸ n) = x` for `n ≤ x`. -/
theorem add_monus_of_le {n x : PTm k} (h : Γ ⊢[PRAAx] le n x) : Γ ⊢[PRAAx] n + monus x n ≐ x :=
  (eq_add_of_le h).eqSymm

/-- `x ∸ n < m` for `n ≤ x < n + m`. -/
theorem monus_lt {n m x : PTm k} (h : Γ ⊢[PRAAx] le n x) (hx : Γ ⊢[PRAAx] lt x (n + m)) :
    Γ ⊢[PRAAx] lt (monus x n) m := by
  ipra_le! with [eq_add_of_le h, hx]

/-! ## The tables -/

/-- The right injection table `x ↦ n + x`; variables `0 = x`, `1 = n`. -/
def inrT : PTm 2 := var 1 + var 0

/-- The code of `inl : [n] → [n + m]`. -/
abbrev inlc (n m : PTm k) : PTm k := code idT n (n + m) zero
/-- The code of `inr : [m] → [n + m]`. -/
abbrev inrc (n m : PTm k) : PTm k := code inrT m (n + m) n

/-- The concatenated entry; variables `0 = x`, `1 = ⟨n, ⟨c, ⟨f, g⟩⟩⟩`. -/
def cpT : PTm 2 :=
  sg (monus (fstT (var 1)) (var 0)) *
      dg (fstT (sndT (var 1))) (var 0) (fstT (sndT (sndT (var 1)))) +
    monus one (sg (monus (fstT (var 1)) (var 0))) *
      dg (fstT (sndT (var 1))) (monus (var 0) (fstT (var 1))) (sndT (sndT (sndT (var 1))))

/-- The code of the copairing `[f, g] : [n + m] → [c]`. -/
abbrev copairc (n m c f g : PTm k) : PTm k :=
  code cpT (n + m) c (pairT n (pairT c (pairT f g)))

theorem cpT_at (x n c f g : PTm k) :
    Γ ⊢[PRAAx] inst2 cpT x (pairT n (pairT c (pairT f g))) ≐
      sg (monus n x) * dg c x f + monus one (sg (monus n x)) * dg c (monus x n) g := by
  simp [inst2, cpT]
  ipra_rw [fst_pair _ _, snd_pair _ _, fst_pair _ _, snd_pair _ _, fst_pair _ _, snd_pair _ _]

/-- The concatenated entry on the left half. -/
theorem cp_entry_lt {x n c f g : PTm k} (hx : Γ ⊢[PRAAx] lt x n) :
    Γ ⊢[PRAAx] inst2 cpT x (pairT n (pairT c (pairT f g))) ≐ dg c x f := by
  have hne : Γ ⊢[PRAAx] neg (monus n x ≐ zero) := by
    ipra_enter [hz] with [hx]
    exact le_lt_absurd _ hz hx
  ipra_rw [cpT_at _ _ _ _ _, sg_of_ne hne, monus_self _]
  ipra_ring

/-- The concatenated entry on the right half. -/
theorem cp_entry_ge {x n c f g : PTm k} (hx : Γ ⊢[PRAAx] le n x) :
    Γ ⊢[PRAAx] inst2 cpT x (pairT n (pairT c (pairT f g))) ≐ dg c (monus x n) g := by
  ipra_rw [cpT_at _ _ _ _ _, sg_of_zero hx, monus_zero _]
  ipra_ring

theorem shift_add' (a b : PTm k) : Syn.shift (a + b) = Syn.shift a + Syn.shift b := by
  simp [Syn.shift]

theorem shift_inlc (n m : PTm k) : Syn.shift (inlc n m) = inlc (Syn.shift n) (Syn.shift m) := by
  simp [Syn.shift]

theorem shift_inrc (n m : PTm k) : Syn.shift (inrc n m) = inrc (Syn.shift n) (Syn.shift m) := by
  simp [Syn.shift]

theorem shift_copairc (n m c f g : PTm k) :
    Syn.shift (copairc n m c f g) =
      copairc (Syn.shift n) (Syn.shift m) (Syn.shift c) (Syn.shift f) (Syn.shift g) := by
  simp [Syn.shift]

/-! ## Entrywise evaluation -/

/-- `ev(inl, x) = x` for `x < n`. -/
theorem inl_ev {n m x : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n)) (hx : Γ ⊢[PRAAx] lt x n) :
    Γ ⊢[PRAAx] dg (n + m) x (inlc n m) ≐ x := by
  have e : inst2 idT x (zero : PTm k) = x := by simp [inst2, idT]
  simpa [e] using ev_curry_of_lt idT (p := (zero : PTm k)) (add_pos (m := m) hn) hx
    (by rw [e]; exact lt_add_right hx)

/-- `ev(inr, x) = n + x` for `x < m`. -/
theorem inr_ev {n m x : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n)) (hx : Γ ⊢[PRAAx] lt x m) :
    Γ ⊢[PRAAx] dg (n + m) x (inrc n m) ≐ n + x := by
  have e : inst2 inrT x n = n + x := by simp [inst2, inrT]
  simpa [e] using ev_curry_of_lt inrT (p := n) (add_pos (m := m) hn) hx
    (by rw [e]; exact add_lt_add hx)

/-- `ev([f, g], x) = ev(f, x)` for `x < n`. -/
theorem cp_ev_lt {n m c f g x : PTm k} (hc : Γ ⊢[PRAAx] c ≐ succ (pred c))
    (hx : Γ ⊢[PRAAx] lt x n) : Γ ⊢[PRAAx] dg c x (copairc n m c f g) ≐ dg c x f := by
  ipra_rw [ev_curry cpT hc (lt_add_right hx) (pairT n (pairT c (pairT f g))), cp_entry_lt hx,
    rem_of_lt hc (dg_lt hc _ _)]

/-- `ev([f, g], x) = ev(g, x ∸ n)` for `n ≤ x < n + m`. -/
theorem cp_ev_ge {n m c f g x : PTm k} (hc : Γ ⊢[PRAAx] c ≐ succ (pred c))
    (hx : Γ ⊢[PRAAx] le n x) (hx' : Γ ⊢[PRAAx] lt x (n + m)) :
    Γ ⊢[PRAAx] dg c x (copairc n m c f g) ≐ dg c (monus x n) g := by
  ipra_rw [ev_curry cpT hc hx' (pairT n (pairT c (pairT f g))), cp_entry_ge hx,
    rem_of_lt hc (dg_lt hc _ _)]

theorem inl_pt {t n m c f g : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n))
    (hc : Γ ⊢[PRAAx] c ≐ succ (pred c)) (ht : Γ ⊢[PRAAx] lt t n) :
    Γ ⊢[PRAAx] inst2 cmT t (pairT (n + m) (pairT c (pairT (copairc n m c f g) (inlc n m)))) ≐
      inst2 evT t (pairT c f) := by
  ipra_rw [cmT_at _ _ _ _ _, inl_ev hn ht, cp_ev_lt hc ht, evT_at _ _ _]

theorem inr_pt {t n m c f g : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n))
    (hc : Γ ⊢[PRAAx] c ≐ succ (pred c)) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] inst2 cmT t (pairT (n + m) (pairT c (pairT (copairc n m c f g) (inrc n m)))) ≐
      inst2 evT t (pairT c g) := by
  ipra_rw [cmT_at _ _ _ _ _, inr_ev hn ht, cp_ev_ge hc (le_add_right n t) (add_lt_add ht),
    add_monus_left _ _, evT_at _ _ _]

theorem uniq_pt {x n m c h : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n))
    (hc : Γ ⊢[PRAAx] c ≐ succ (pred c)) (hx : Γ ⊢[PRAAx] lt x (n + m)) :
    Γ ⊢[PRAAx] inst2 cpT x (pairT n (pairT c (pairT (cmpc n (n + m) c h (inlc n m))
        (cmpc m (n + m) c h (inrc n m))))) ≐
      inst2 evT x (pairT c h) := by
  ipra_cases lt_or_le x n as [hl, hg] with [hn, hc, hx]
  · ipra_rw [cp_entry_lt hl, ev_comp hc hl, inl_ev hn hl, evT_at _ _ _]
  · have hm := monus_lt hg hx
    ipra_rw [cp_entry_ge hg, ev_comp hc hm, inr_ev hn hm, add_monus_of_le hg, evT_at _ _ _]

/-! ## The arrows and the universal property -/

private theorem code_eq_of_entry (t : PTm 2) {N m q u : PTm k}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hu : Γ ⊢[PRAAx] lt u (pw m N))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 t (var 0) (Syn.shift q) ≐ inst2 evT (var 0) (Syn.shift (pairT m u))))) :
    Γ ⊢[PRAAx] code t N m q ≐ u :=
  (code_congr t evT (q' := pairT m u)
    (.allI (.impI (congrAp2 remF (.impE h.allOpen.wk Prf.hyp0) (.eqRefl _))))).eqTrans
    (curry_ev hm hu)

/-- `inl : [n] → [n + m]`. -/
theorem inl_hom {n m : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n)) :
    Γ ⊢[PRAAx] finSet.hom n (n + m) (inlc n m) := by
  rw [fs_hom]
  exact .andI hn (.andI (add_pos hn) (code_lt idT (add_pos hn) n zero))

/-- `inr : [m] → [n + m]`. -/
theorem inr_hom {n m : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n))
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) : Γ ⊢[PRAAx] finSet.hom m (n + m) (inrc n m) := by
  rw [fs_hom]
  exact .andI hm (.andI (add_pos hn) (code_lt inrT (add_pos hn) m n))

/-- `[f, g] : [n + m] → [c]`. -/
theorem copair_hom {n m c f g : PTm k} (hf : Γ ⊢[PRAAx] finSet.hom n c f) :
    Γ ⊢[PRAAx] finSet.hom (n + m) c (copairc n m c f g) := by
  rw [fs_hom] at hf ⊢
  ipra_obtain ⟨hn, hc, _⟩ := hf
  exact .andI (add_pos hn) (.andI hc (code_lt cpT hc (n + m) _))

/-- `[f, g] ∘ inl = f`. -/
theorem copair_inl {n m c f g : PTm k} (hf : Γ ⊢[PRAAx] finSet.hom n c f) :
    Γ ⊢[PRAAx] cmpc n (n + m) c (copairc n m c f g) (inlc n m) ≐ f := by
  rw [fs_hom] at hf
  ipra_obtain ⟨hn, hc, hlt⟩ := hf
  refine code_eq_of_entry cmT hc hlt ?_
  ipra_enter [ht] with [hn, hc] using [shift_pos]
  exact inl_pt hn hc ht

/-- `[f, g] ∘ inr = g`. -/
theorem copair_inr {n m c f g : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n))
    (hg : Γ ⊢[PRAAx] finSet.hom m c g) :
    Γ ⊢[PRAAx] cmpc m (n + m) c (copairc n m c f g) (inrc n m) ≐ g := by
  rw [fs_hom] at hg
  ipra_obtain ⟨_, hc, hlt⟩ := hg
  refine code_eq_of_entry cmT hc hlt ?_
  ipra_enter [ht] with [hn, hc] using [shift_pos]
  exact inr_pt hn hc ht

/-- Uniqueness of the copairing: `[h ∘ inl, h ∘ inr] = h` for `h : [n + m] → [c]`. -/
theorem copair_unique {n m c h : PTm k} (hn : Γ ⊢[PRAAx] n ≐ succ (pred n))
    (hh : Γ ⊢[PRAAx] finSet.hom (n + m) c h) :
    Γ ⊢[PRAAx] copairc n m c (cmpc n (n + m) c h (inlc n m)) (cmpc m (n + m) c h (inrc n m)) ≐
      h := by
  rw [fs_hom] at hh
  ipra_obtain ⟨_, hc, hlt⟩ := hh
  refine code_eq_of_entry cpT hc hlt ?_
  ipra_enter [hx] with [hn, hc] using [shift_pos]
  exact uniq_pt hn hc hx

end LeanProofs.IPRA.Foundations.FiniteSetCoproducts
