import IPRADerivations.Foundations.SignedDotRemainder
import IPRADerivations.Core.BinderTactics

/-! # Testing divisibility of a signed row

The residues are natural terms, so a single bounded sum detects any
nonzero residue without cancellation between signed entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def testDiv (f : ZB) (N x P : PTm n) : PTm n :=
  eqb (ap2 (sumF (digit f)) N (pairT P x)) zero

ipra_subst testDiv [subst_eqb,subst_ap2,subst_pairT]

theorem divides_at (f : ZB) (N x P i : PTm n)
    (h : Γ ⊢[PRAAx] le one (testDiv f N x P)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] remainder (f.val i x) P ≐ zero :=
  (digit_at f P x i).eqSymm.eqTrans
    (sum_zero_elim (digit f) (Common.eq_of_eqb_compl_zero h) hi)

theorem testDiv_of_all (f : ZB) (N x P : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      remainder (f.val (var 0) (Syn.shift x)) (Syn.shift P) ≐ zero)) :
    Γ ⊢[PRAAx] le one (testDiv f N x P) := by
  refine Common.eqb_compl_zero_of_eq
    (sum_zero_of_bounded (digit f) (pairT P x) N (.allImpI ?_))
  rw [shift_pairT]
  exact (digit_at f _ _ _).eqTrans h.allImpOpen

theorem testDiv_iff_all (f : ZB) (N x P : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv f N x P))
      (Fm.all (lt (var 0) (Syn.shift N) ⟶
        remainder (f.val (var 0) (Syn.shift x)) (Syn.shift P) ≐ zero)) := by
  refine .iffI ?_ (.impI (testDiv_of_all _ _ _ _ Prf.hyp0))
  ipra_enter [h,hi] using [subst_testDiv]
  exact divides_at _ _ _ _ _ h hi

#print axioms testDiv_iff_all
#print axioms subst_testDiv
#print axioms divides_at
#print axioms testDiv_of_all

end LeanProofs.IPRA.ZB
