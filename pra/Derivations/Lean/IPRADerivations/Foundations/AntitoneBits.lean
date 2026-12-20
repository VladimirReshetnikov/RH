import IPRADerivations.Core.Header
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.BoundedInductTactic

/-!
# Counting an initial segment of ones

The sum of a decreasing sequence of bits is its cutoff. This applies, for
example, to the column selection test in a Smith decomposition.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Foundations.AntitoneBits

open_ipra
open LeanProofs.IPRA (one inst2 subst_inst2 sumF sum_zero sum_succ')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_succ_eq_shift (t : PTm n) :
    Syn.subst (fun i => var i.succ) t = Syn.shift t := rfl

private def sharpPrefix (f : PTm 2) (x k r : PTm n) : Fm PTm n :=
  le r k ⋏
    .all (lt (var 0) (Syn.shift r) ⟶ inst2 f (var 0) (Syn.shift x) ≐ one) ⋏
    .all (lt (var 0) (Syn.shift k) ⟶ le (Syn.shift r) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero)

ipra_subst sharpPrefix [BoundedFormulas.subst_up_shift', one]

private theorem sharpPrefix_step (f : PTm 2) (x k r : PTm n)
    (h : Γ ⊢[PRAAx] sharpPrefix f x k r)
    (bit : Γ ⊢[PRAAx] inst2 f k x ≐ zero ⋎ inst2 f k x ≐ one)
    (down : Γ ⊢[PRAAx] le (inst2 f k x) (inst2 f r x)) :
    Γ ⊢[PRAAx] sharpPrefix f x (succ k) (r + inst2 f k x) := by
  ipra_cases bit as [hz, ho] with [h, down]
  · ipra_rw [hz, add_zero r] using [subst_sharpPrefix]
    unfold sharpPrefix
    refine .andI (le_trans h.andE₁ (le_succ_self k)) (.andI h.andE₂.andE₁ ?_)
    ipra_enter [hi, lower] with [hz, h] using [subst_sharpPrefix]
    ipra_cases (Order.lt_succ_cases hi) as [old, last] with [hz, h, lower]
    · ipra_elim h.andE₂.andE₂ at (var 0) with [old, lower]
    · ipra_rw [last]
      exact hz
  · -- A one at k rules out an earlier zero at the cutoff r.
    have full : (inst2 f k x ≐ one) :: Γ ⊢[PRAAx] r ≐ k := by
      ipra_cases (lt_or_eq_of_le h.andE₁) as [before, eq] with [h, ho, down]
      · have off : lt r k :: (inst2 f k x ≐ one) :: Γ ⊢[PRAAx] inst2 f r x ≐ zero := by
          ipra_elim h.andE₂.andE₂ at r with [before, le_refl r]
        exact lt_irrefl zero _ (le_congr ho off down)
      · exact eq
    ipra_rw [(congrAdd full ho).eqTrans (succ_eq_add_one k).eqSymm] using [subst_sharpPrefix]
    unfold sharpPrefix
    refine .andI (le_refl _) (.andI ?_ ?_)
    · ipra_enter [hi] with [ho, full, h] using [subst_sharpPrefix]
      ipra_cases (Order.lt_succ_cases hi) as [old, last] with [ho, full, h]
      · ipra_elim h.andE₂.andE₁ at (var 0) with [lt_congr (.eqRefl _) full.eqSymm old]
      · ipra_rw [last]
        exact ho
    · ipra_enter [hi, lower]
      exact lt_irrefl _ _ (lt_of_lt_of_le hi lower)

/-- Summing a `{0, 1}`-valued antitone bounded predicate computes a sharp cutoff prefix `r ≤ m`:
every `j < r` evaluates to `1`, and every `j` with `r ≤ j < m` evaluates to `0`. -/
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
  change Γ ⊢[PRAAx] sharpPrefix f x m (ap2 (sumF f) m x)
  ipra_binduct_upto m using [subst_sharpPrefix, subst_ap2]
  · ipra_rw [sum_zero f x] using [subst_sharpPrefix]
    unfold sharpPrefix
    refine .andI (le_refl _) (.andI ?_ ?_)
    · ipra_enter [hi]
      exact lt_zero_absurd _ hi
    · ipra_enter [hi]
      exact lt_zero_absurd _ hi
  · ipra_step [ih, hk]
    ipra_scope k _ Δ shifting [x]
    ipra_rw [sum_succ' f k x'] using [subst_sharpPrefix]
    refine sharpPrefix_step f x' k _ ih (h01.allOpen.wk.wk.impE hk) ?_
    have earlier := lt_of_le_of_lt ih.andE₁ hk
    ipra_specialize (hanti.shift.wk.wk : Δ ⊢[PRAAx] _) at (ap2 (sumF f) k x') as row
      with [earlier] using [Fm.shift, BoundedFormulas.subst_up_shift', subst_succ_eq_shift]
    ipra_elim row at k with [hk, ih.andE₁] using [subst_succ_eq_shift]

#print axioms antitone_bool_sum_prefix

end LeanProofs.IPRA.Foundations.AntitoneBits
