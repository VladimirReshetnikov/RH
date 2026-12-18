import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Foundations.NaturalGram
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics

/-! A sum indexed by retained positions equals the sum over the original
indices with rejected terms set to zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredSum

open_ipra exports
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.BoundedReflection (sg_cases sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rank_sum_succ (K f : PTm 2) (i y x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) (rank K (succ i) y) x ≐
      ap2 (sumF f) (rank K i y) x + sg (inst2 K i y) * inst2 f (rank K i y) x := by
  ipra_rw [rank_succ]
  ipra_cases (sg_cases (inst2 K i y)) as [drop,keep]
  · ipra_rw [drop,add_zero,zero_mul,add_zero]
  · ipra_rw [keep,← succ_eq_add_one,one_mul]
    exact sum_succ' _ _ _

theorem filtered_sum (K f g : PTm 2) (P y x z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      inst2 g (var 0) (Syn.shift z) ≐ sg (inst2 K (var 0) (Syn.shift y)) *
        inst2 f (rank K (var 0) (Syn.shift y)) (Syn.shift x))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (rank K P y) x ≐ ap2 (sumF g) P z := by
  ipra_induct_upto P using [rank]
  · ipra_rw [rank_zero,sum_zero,sum_zero]
  · ipra_step [ih,hi] using [rank]
    refine (rank_sum_succ K f _ _ _).eqTrans ?_
    exact (congrAdd ih (h.allOpen.wk.wk.impE hi).eqSymm).eqTrans (sum_succ' g _ _).eqSymm

/-- To sum over the retained indices, it suffices to match the
original summands at the ranks of those indices. -/
theorem rank_sum (K f g : PTm 2) (P y x z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      neg (inst2 K (var 0) (Syn.shift y) ≐ zero) ⟶
      inst2 f (rank K (var 0) (Syn.shift y)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (rank K P y) x ≐ NaturalGram.dot g (sgB K) P z y := by
  unfold NaturalGram.dot
  refine filtered_sum _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [rank]
  refine (NaturalGram.terms_at _ _ _ _ _).eqTrans ((mul_comm _ _).eqTrans ?_)
  rw [inst2_sgB]
  have e := h.allOpen.wk.impE hi
  ipra_cases (eq_or_ne (inst2 K (var 0) (Syn.shift y)) zero) as [bad,ok] with [e]
  · exact (mul_eq_zero_of_left (sg_of_zero bad)).eqTrans (mul_eq_zero_of_left (sg_of_zero bad)).eqSymm
  exact congrMul (.eqRefl _) (e.impE ok).eqSymm

#print axioms filtered_sum
#print axioms rank_sum

end LeanProofs.IPRA.Foundations.FilteredSum
