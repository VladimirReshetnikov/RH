import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.BinderTactics

/-!
# Finding a nonzero summand

Bounded search on a natural row either certifies a zero sum or produces
its first nonzero entry. The same search applies to a permutation row
of mass one and to a character class with a nonzero count.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedReflection

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2)

theorem shift_exB (N x : PTm n) :
    Syn.shift (exB f N x) = exB f (Syn.shift N) (Syn.shift x) := by
  simp [exB, allB, Syn.shift]

/-- The two outcomes of searching a row of natural terms. -/
theorem sum_or_wit (N x : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF f) N x ≐ zero) ⋎
      (lt (wit f N x) N ⋏ neg (inst2 f (wit f N x) x ≐ zero)) := by
  refine .orE (ex_cases f N x) ?_ (.orI₂ (ex_elim f Prf.hyp0))
  ipra_branch miss
  refine .orI₁ (sum_zero_of_bounded f x N ?_)
  ipra_enter [hi] with [miss]
  exact ex_none f miss hi

/-- The bounded search succeeds if the sum is nonzero. -/
theorem wit_of_sum_ne_zero {N x : PTm n} (h : Γ ⊢[PRAAx] neg (ap2 (sumF f) N x ≐ zero)) :
    Γ ⊢[PRAAx] lt (wit f N x) N ⋏ neg (inst2 f (wit f N x) x ≐ zero) :=
  .orE (sum_or_wit f N x) (.botE _ (h.wk.impE Prf.hyp0)) Prf.hyp0

/-- In particular, a row summing to one supplies an index. -/
theorem wit_of_sum_one {N x : PTm n} (h : Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ one) :
    Γ ⊢[PRAAx] lt (wit f N x) N ⋏ neg (inst2 f (wit f N x) x ≐ zero) :=
  wit_of_sum_ne_zero f (.impI (one_ne_zero _ (h.wk.eqSymm.eqTrans Prf.hyp0)))

#print axioms sum_or_wit
#print axioms wit_of_sum_ne_zero
#print axioms wit_of_sum_one

end LeanProofs.IPRA.Foundations.BoundedReflection
