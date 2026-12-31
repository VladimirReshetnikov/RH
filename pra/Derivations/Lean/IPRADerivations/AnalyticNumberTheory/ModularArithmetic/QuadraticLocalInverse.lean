import IPRADerivations.Algebra.QuadraticInverseReverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticLocalRectangle

/-! # Principal congruence of local invertible matrices

A one-sided inverse at each prime power yields both inverse laws.
Testing B C against the identity then compares A and C entry by entry.
All local factors of the modulus use the same dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic.PrimePowerCRT (primePart subst_primePart part_positive)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localInverse (A B : QBody) (a b : ZT n) (K N x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    inverseRows A B (liftZ a) (liftZ b) (ZT.ofNat one) (primePart (var 0) (Syn.shift K))
      (Syn.shift N) (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift y)))

ipra_subst localInverse [Fermat.subst_prime,subst_primePart,subst_inverseRows,subst_pairT,
  liftZ,ZT.subst_up_shift,ZT.subst_ofNat]

theorem local_inverse_reverse (A B : QBody) (a b : ZT n) (K N x y : PTm n)
    (h : Γ ⊢[PRAAx] localInverse A B a b K N x y) :
    Γ ⊢[PRAAx] localInverse B A a b K N y x := by
  refine .allI (.impI (.impI ?_))
  exact inverse_rows_reverse A B _ _ _ _ _ _ (part_positive _ _ .hyp0) (step_of_all h)

theorem local_inverse_iff (A B C : QBody) (a b : ZT n) (K N x y z : PTm n)
    (h : Γ ⊢[PRAAx] localInverse A B a b K N x y)
    (g : Γ ⊢[PRAAx] localInverse B A a b K N y x) :
    Γ ⊢[PRAAx] Fm.iff (localInverse B C a b K N y z) (localRect A C K N N x z) := by
  refine .iffI ?_ ?_ <;> ipra_enter [v] with [h,g]
  · unfold localRect
    refine .allI (.impI (.impI ?_))
    exact (inverse_rows_iff_rect A B C _ _ _ _ _ _ _
      (part_positive _ _ .hyp0) (step_of_all h) (step_of_all g)).iffMp (step_of_all v)
  · unfold localInverse
    refine .allI (.impI (.impI ?_))
    exact (inverse_rows_iff_rect A B C _ _ _ _ _ _ _
      (part_positive _ _ .hyp0) (step_of_all h) (step_of_all g)).iffMpr (step_of_all v)

#print axioms subst_localInverse
#print axioms local_inverse_reverse
#print axioms local_inverse_iff

end LeanProofs.IPRA.QBody
