import IPRADerivations.Algebra.FiniteAlgebra.CyclicConjugation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingDilation

/-! # The adjoint on the rational cyclic ring

Multiplication of indices by minus one gives the adjoint on the quotient.
Every cyclic basis element has its adjoint as inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (minus_one_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d u v i : PTm n}

theorem dilation_commute (hd : Γ ⊢[PRAAx] le two d)
    (hu : Γ ⊢[PRAAx] gcd u d ≐ one) (hv : Γ ⊢[PRAAx] gcd v d ≐ one) (a : Carrier Γ d) :
    dilation hd hu (dilation hd hv a) = dilation hd hv (dilation hd hu a) := by
  induction a using vector_ind Γ d
  rename_i X
  change ofVector Γ d (dilate d u (dilate d v X)) = ofVector Γ d (dilate d v (dilate d u X))
  have h1 := le_trans Common.one_le_two hd
  refine of_congr Γ d ?_
  refine ipra_chain [dilate_comp u v X h1, ?_, ← dilate_comp v u X h1]
  ipra_congr_app dilate [.eqRefl d,mul_comm u v,.eqRefl X] using [subst_dilate]

def adjoint (hd : Γ ⊢[PRAAx] le two d) : Carrier Γ d →+* Carrier Γ d :=
  dilation hd (minus_one_unit d (Common.pos_of_two_le hd))

theorem of_conjugate (X : PTm n) (hd : Γ ⊢[PRAAx] le two d) :
    ofVector Γ d (cyclicConjugate d X) = adjoint hd (ofVector Γ d X) :=
  (of_congr Γ d (cyclic_conjugate_dilate d X)).trans (of_reduce Γ d _)

theorem adjoint_involutive (hd : Γ ⊢[PRAAx] le two d) (a : Carrier Γ d) :
    adjoint hd (adjoint hd a) = a := by
  induction a using vector_ind Γ d
  rename_i X
  rw [← of_conjugate X hd, ← of_conjugate (cyclicConjugate d X) hd]
  exact (of_congr Γ d (cyclic_conjugate_involutive d X)).trans (of_reduce Γ d X)

theorem basis_mul_adjoint (hd : Γ ⊢[PRAAx] le two d) (hi : Γ ⊢[PRAAx] lt i d) :
    ofVector Γ d (rationalBasis d i) * adjoint hd (ofVector Γ d (rationalBasis d i)) = 1 := by
  rw [← of_conjugate _ hd]
  exact of_congr Γ d (cyclic_mul_conjugate_basis hi)

theorem adjoint_dilation (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one)
    (a : Carrier Γ d) :
    adjoint hd (dilation hd hu a) = dilation hd hu (adjoint hd a) :=
  dilation_commute hd (minus_one_unit d (Common.pos_of_two_le hd)) hu a

#print axioms dilation_commute
#print axioms adjoint
#print axioms of_conjugate
#print axioms adjoint_involutive
#print axioms basis_mul_adjoint
#print axioms adjoint_dilation

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open CyclicRing (of_exact of_conjugate of_product reduce_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}

theorem cyclic_conjugate_product (X Y : PTm n) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] cyclicConjugate d (rationalProduct (cyclicTensor d) d X Y) ≐
      rationalProduct (cyclicTensor d) d (cyclicConjugate d X) (cyclicConjugate d Y) := by
  refine of_exact Γ d (reduce_cyclic_conjugate _ _) (reduce_product _ _ _ _) ?_
  rw [of_conjugate _ hd,of_product,map_mul,of_product,of_conjugate _ hd,of_conjugate _ hd]

#print axioms cyclic_conjugate_product

end LeanProofs.IPRA.Algebra.FiniteAlgebra
