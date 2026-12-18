import IPRADerivations.Foundations.FiniteLargestFiber
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.SumLemmas

/-! # Counting the complement of a finite image

If every value in a bounded range is accounted for once, either by
a preimage or by a complementary test, the sum of that test is the
difference between the range size and the domain size. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FiberComplement

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteLargestFiber

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_complement (f g : PTm 2) (M R x y : PTm n)
    (ran : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift R)))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      count f (Syn.shift M) (Syn.shift x) (var 0) + inst2 g (var 0) (Syn.shift y) ≐ one)) :
    Γ ⊢[PRAAx] ap2 (sumF g) R y ≐ monus R M := by
  refine (Common.monus_of_eq ?_).eqSymm
  refine Prf.eqTrans ?_ (congrAdd (class_counts_total f M R x ran) (.eqRefl _))
  refine Prf.eqTrans ?_ (PairedSum.sum_mix _ _ _ _ _)
  refine Prf.eqSymm (Prf.eqTrans (SumTactics.sum_const_of _ _ one _ ?_) (Common.mul_one_right _))
  ipra_enter [hj]
  exact (PairedSum.mix_at _ _ _ _ _).eqTrans (rows.allOpen.wk.impE hj)

#print axioms sum_complement

end LeanProofs.IPRA.Foundations.FiberComplement
