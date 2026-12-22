import IPRADerivations.Core.Header
import IPRADerivations.Core.InductionSubstitution
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.Search
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumSplit

/-!
# Counting an initial segment of ones

Bounded search gives the index of the first zero, or the upper bound
if the body never vanishes. Antitonicity makes the entire suffix zero,
so this index is also the sum. Applications include column selection
in Smith decomposition and dyadic approximation of rational powers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.AntitoneBits

open_ipra
open LeanProofs.IPRA.InductTactics (subst_var_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sharpPrefix (f : PTm 2) (x k r : PTm n) : Fm PTm n :=
  le r k ⋏
    .all (lt (var 0) (Syn.shift r) ⟶ inst2 f (var 0) (Syn.shift x) ≐ one) ⋏
    .all (lt (var 0) (Syn.shift k) ⟶ le (Syn.shift r) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero)

ipra_subst sharpPrefix [one]

/-- A sum with ones below `t` and zeros from `t` to `m` counts exactly `t` terms. -/
theorem sum_of_prefix (f : PTm 2) {m x t : PTm n} (cap : Γ ⊢[PRAAx] le t m)
    (first : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift t) ⟶ inst2 f (var 0) (Syn.shift x) ≐ one))
    (rest : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ le (Syn.shift t) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ t := by
  have prefixSum : Γ ⊢[PRAAx] ap2 (sumF f) t x ≐ t :=
    (sum_congr_bounded f (one : PTm 2) x x t (by simpa [inst2] using first)).eqTrans (sum_one_body t x)
  have split := eq_add_of_le cap
  refine (congrAp2 (sumF f) split (.eqRefl x)).eqTrans ((sum_split f _ _ x).eqTrans
    ((congrAdd prefixSum ?_).eqTrans (add_zero _)))
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  rw [show Syn.shift (pairT t x) = pairT (Syn.shift t) (Syn.shift x) by simp [Syn.shift]]
  refine (inst2_offB_pair f _ _ _).eqTrans ?_
  ipra_scope i _ Δ
  have cutoff : Γ.map Fm.shift ⊢[PRAAx]
      Syn.shift m ≐ Syn.shift t + Syn.shift (monus m t) := by
    simpa only [Syn.shift, PTm.subst_add] using Order.shift_eq split
  have hi : Δ ⊢[PRAAx] lt (Syn.shift t + i) (Syn.shift m) :=
    le_congr (add_succ _ _) cutoff.wk.eqSymm (add_le_add_left _ Prf.hyp0)
  ipra_elim (rest.shift.wk : Δ ⊢[PRAAx] _) at (Syn.shift t + i)
    with [hi, le_add_right (Syn.shift t) i]
    using [Fm.shift, Syn.subst_up_shift, subst_var_succ]

/-- The sum of a decreasing sequence of bits is its cutoff. -/
theorem antitone_bool_sum_prefix (f : PTm 2) (m x : PTm n)
    (h01 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ zero ⋎ inst2 f (var 0) (Syn.shift x) ≐ one)))
    (hanti : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        le (var 1) (var 0) ⟶
        le (inst2 f (var 0) (Syn.shift (Syn.shift x)))
          (inst2 f (var 1) (Syn.shift (Syn.shift x)))))) :
    let r := ap2 (sumF f) m x
    Γ ⊢[PRAAx] le r m ⋏
      .all (lt (var 0) (Syn.shift r) ⟶ inst2 f (var 0) (Syn.shift x) ≐ one) ⋏
      .all (lt (var 0) (Syn.shift m) ⟶ le (Syn.shift r) (var 0) ⟶
        inst2 f (var 0) (Syn.shift x) ≐ zero) := by
  intro r
  let t := Search.mu f m x
  have cap : Γ ⊢[PRAAx] le t m := (Search.search_spec (f := f) m t x).andE₁
  have first : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift t) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ one) := by
    ipra_enter [hi] with [cap] using [t, Search.mu, subst_ap2]
    exact .orE (h01.allOpen.wk.impE (lt_of_lt_of_le hi cap))
      (.botE _ (.impE (Search.search_minimal hi).wk Prf.hyp0)) Prf.hyp0
  have rest : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ le (Syn.shift t) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero) := by
    ipra_enter [hi, lower] using [t, Search.mu, subst_ap2]
    ipra_scope _ _ Δ
    let u := Search.mu f (Syn.shift m) (Syn.shift x)
    have hit : Δ ⊢[PRAAx] lt u (Syn.shift m) := lt_of_le_of_lt lower hi
    have off : Δ ⊢[PRAAx] inst2 f u (Syn.shift x) ≐ zero :=
      (Search.search_spec (f := f) (Syn.shift m) u (Syn.shift x)).andE₂.andE₁.impE hit
    refine le_antisymm (le_congr (.eqRefl _) off ?_) (zero_le _)
    ipra_elim (hanti.shift.wk.wk : Δ ⊢[PRAAx] _) at u with [hit] using [Fm.shift, Syn.subst_up_shift, subst_var_succ]
      at (var 0) with [hi, lower] using [subst_var_succ]
  change Γ ⊢[PRAAx] sharpPrefix f x m (ap2 (sumF f) m x)
  ipra_rw [sum_of_prefix f cap first rest] using [subst_sharpPrefix]
  exact .andI cap (.andI first rest)

#print axioms antitone_bool_sum_prefix

end LeanProofs.IPRA.Foundations.AntitoneBits

/-! ## Pointwise consequences for a bit rule in every context

These names retain the namespace of the original dyadic-weight application.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

variable {d : Nat} {Γ : List (Fm PTm d)}

/-- A body whose values are bits and decrease in the index, in rule form (every context, every
parameter). -/
structure AntitoneBits (f : PTm 2) : Prop where
  bit : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (j y : PTm m),
    (Δ ⊢[PRAAx] (inst2 f j y ≐ zero) ⋎ (inst2 f j y ≐ one))
  anti : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {i j : PTm m} (y : PTm m),
    (Δ ⊢[PRAAx] le i j) → (Δ ⊢[PRAAx] le (inst2 f j y) (inst2 f i y))

/-- For an antitone bit sequence, the sum `t` is at most `M`. Each term below `t` is one,
and the term at `t` is zero if `t < M`. -/
theorem sum_threshold (f : PTm 2) (hf : AntitoneBits f) (M j x : PTm d) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) M x) M ⋏
      ((lt j (ap2 (sumF f) M x) ⟶ (inst2 f j x ≐ one)) ⋏
        (lt (ap2 (sumF f) M x) M ⟶ (inst2 f (ap2 (sumF f) M x) x ≐ zero))) := by
  have cut := Foundations.AntitoneBits.antitone_bool_sum_prefix (Γ := Γ) f M x
    (.allI (.impI (hf.bit _ _))) (.allI (.impI (.allI (.impI (.impI (hf.anti _ Prf.hyp0))))))
  refine .andI cut.andE₁ (.andI ?_ ?_)
  · ipra_enter [hj] with [cut]
    ipra_elim cut.andE₂.andE₁ at j with [hj]
  · ipra_enter [ht] with [cut]
    ipra_elim cut.andE₂.andE₂ at (ap2 (sumF f) M x) with [ht, le_refl (ap2 (sumF f) M x)]

theorem sum_threshold_le (f : PTm 2) (hf : AntitoneBits f) (M x : PTm d) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) M x) M :=
  .andE₁ (sum_threshold f hf M M x)

theorem sum_threshold_below (f : PTm 2) (hf : AntitoneBits f) (M x : PTm d) {j : PTm d}
    (hj : Γ ⊢[PRAAx] lt j (ap2 (sumF f) M x)) : Γ ⊢[PRAAx] inst2 f j x ≐ one :=
  .impE (.andE₁ (.andE₂ (sum_threshold f hf M j x))) hj

theorem sum_threshold_at (f : PTm 2) (hf : AntitoneBits f) (M x : PTm d)
    (h : Γ ⊢[PRAAx] lt (ap2 (sumF f) M x) M) :
    Γ ⊢[PRAAx] inst2 f (ap2 (sumF f) M x) x ≐ zero :=
  .impE (.andE₂ (.andE₂ (sum_threshold f hf M M x))) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
