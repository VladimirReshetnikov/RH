import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.MasterCertificate

/-! # Bounds for projections and decoded sequence entries

No well-formedness or index bound is required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceBounds

open_ipra exports
open MasterCertificate (entry drop subst_drop drop_zero drop_succ)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The first component of a pair code is at most the code. -/
theorem first_projection_le (x : PTm k) : Γ ⊢[PRAAx] le (fstT x) x :=
  Common.monus_le_self _ _

private theorem self_le_square (x : PTm k) : Γ ⊢[PRAAx] le x (x*x) := by
  refine .orE (zero_or_succ x) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · have ge : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] le one x :=
      le_congr (.eqRefl _) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le (pred x)))
    exact le_congr (Common.mul_one_right x) (.eqRefl _) (mul_le_mul_left x ge)

/-- The second component of a pair code is at most the code. -/
theorem second_projection_le (x : PTm k) : Γ ⊢[PRAAx] le (sndT x) x :=
  le_trans (Common.monus_le_self _ _) (le_trans (self_le_square _) (isqrt_le x))

theorem drop_le_code (i x : PTm k) : Γ ⊢[PRAAx] le (drop i x) x := by
  ipra_induct i using [subst_drop]
  · exact le_congr (drop_zero x).eqSymm (.eqRefl _) (le_refl _)
  · ipra_step [ih] using [subst_drop]
    exact le_congr (drop_succ _ _).eqSymm (.eqRefl _) (le_trans (second_projection_le _) ih)

/-- A numerical sequence entry is at most the sequence code. -/
theorem entry_le_code (A i : PTm k) : Γ ⊢[PRAAx] le (entry A i) A :=
  le_trans (first_projection_le _) (le_trans (drop_le_code _ _) (second_projection_le A))

#print axioms entry_le_code

end LeanProofs.IPRA.Foundations.SequenceBounds
