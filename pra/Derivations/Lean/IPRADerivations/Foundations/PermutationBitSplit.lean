import IPRADerivations.Foundations.PermutationTableSums
import IPRADerivations.Core.LogicTactics

/-! # Equal sums from a permutation exchanging two parts

Only the marked and unmarked rows on the selected sites have
to correspond. A forward map with a bounded image and a left
inverse suffices. It may have cycles of length greater than two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PermutationTables

open_ipra
open MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If two flags are complementary and each excludes a term,
the terms cannot both contribute. -/
theorem disjoint_of_flip {u v x y : PTm n}
    (a : Γ ⊢[PRAAx] u*x ≐ zero) (b : Γ ⊢[PRAAx] v*y ≐ zero)
    (flip : Γ ⊢[PRAAx] x+y ≐ one) :
    Γ ⊢[PRAAx] u*v ≐ zero := by
  ipra_lc 𝔞 v*natEq a + 𝔞 u*natEq b - 𝔞 u*𝔞 v*natEq flip

private theorem zero_test {x y : PTm n} (e : Γ ⊢[PRAAx] x+y ≐ one) :
    Γ ⊢[PRAAx] eqb x zero ≐ y := by
  unfold eqb
  ipra_rw [monus_zero,zero_monus,add_zero]
  exact Common.monus_of_eq e.eqSymm

/-- A zero test on the image equals the nonzero test on the source
after masking. Only the selected rows must carry complementary bits. -/
theorem flip_mask {w v x y : PTm n} (bit : Γ ⊢[PRAAx] w ≐ zero ⋎ w ≐ one)
    (same : Γ ⊢[PRAAx] w ≐ v) (flip : Γ ⊢[PRAAx] w ≐ one ⟶ x+y ≐ one) :
    Γ ⊢[PRAAx] w*monus one (eqb x zero) ≐ v*eqb y zero := by
  refine Prf.eqTrans ?_ (congrMul same (.eqRefl _))
  ipra_cases bit as [off,on] with [flip]
  · exact (mul_eq_zero_of_left off).eqTrans (mul_eq_zero_of_left off).eqSymm
  · have e := flip.impE on
    have r := (add_comm y x).eqTrans e
    exact congrMul (.eqRefl _) ((congrMonus (.eqRefl _) (zero_test e)).eqTrans
      ((Common.monus_of_eq r.eqSymm).eqTrans (zero_test r).eqSymm))

/-- The parts may have different summands and different parameters. -/
theorem equal_partition (f g : PTm 2) (A B Q x y C : PTm n)
    (perm : Γ ⊢[PRAAx] siteMap A B Q)
    (total : Γ ⊢[PRAAx] ap2 (sumF f) Q x + ap2 (sumF g) Q y ≐ C)
    (swap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (entry (Syn.shift A) (var 0)) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF f) Q x ≐ ap2 (sumF g) Q y ⋏ two*ap2 (sumF f) Q x ≐ C := by
  have equal := reindex_left_inverse g f A B Q y x perm swap
  exact .andI equal (by ipra_lc natEq equal + natEq total)

#print axioms disjoint_of_flip
#print axioms flip_mask
#print axioms equal_partition

end LeanProofs.IPRA.Foundations.PermutationTables
