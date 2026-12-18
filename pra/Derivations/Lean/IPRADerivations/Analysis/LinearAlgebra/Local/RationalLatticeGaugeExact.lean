import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicRadius
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGaugeProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeTransfer

/-!
# Exact multiplication of lattice gauges in residue dimension one

If vₚ(det W)=1, an integral Y commuting with W and of finite depth
k generates the same row lattice as W^k. Right multiplication by Y
therefore adds exactly its gauge, for every integral X. Neither X
nor the product is required to be nonsingular.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Polynomials.Valuations
open RationalCyclicAction (commutes difference)
open RationalCyclotomicLattice (shift measured_shift)
open RationalLocalModuleLength (isModLattice)
open RationalMatrixAlgebra
open RationalPrimeValuation (value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m d U h X Y k : PTm n}

namespace RationalLatticeDivisibility

theorem gauge_identity (a : Γ ⊢[PRAAx] valid p W m d) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] valEq (gauge p W m d (identityMat m)) valZero := by
  have y := a.andE₂.andE₂.andE₁
  have x := integralRect_identityMat _ m a.andE₁
  have e := gauge_congr a (integralRect_matMul _ _ _ _ _ _ a.andE₁ x y.andE₁)
    y.andE₁ (matMul_id_left _ _ _)
  exact .andI (valAdd_cancel_le_right (finite_of_determinant a hm y.andE₁ y.andE₂)
    (valLE_trans (gauge_mul a (matEq_refl _ _ _) x y.andE₁)
      (valLE_trans e.andE₁ (valAdd_zero_left _).andE₂))) (valLE_zero_left _)

theorem shift_of_depth (a : Γ ⊢[PRAAx] valid p W m d)
    (w : Γ ⊢[PRAAx] isModLattice p W m one)
    (small : Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (ZT.ofNat one))
    (c : Γ ⊢[PRAAx] commutes Y W m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (t : Γ ⊢[PRAAx] depth p W m Y k) (out : Γ ⊢[PRAAx] neg (depth p W m Y (succ k))) :
    Γ ⊢[PRAAx] shift p W m Y k := by
  have b := determinant_of_depth a w small c t out
  have q := power_basis k a.andE₁ a.andE₂.andE₂.andE₁
  refine .andI (.andI y b.andE₁) (.andI c (.andI t
    (reverse a.andE₁ (.andI y b.andE₁) q.andE₁ t (ZT.derive ?_))))
  rw [ZT.toZ_eq b.andE₂,ZT.toZ_eq q.andE₂,ZT.toZ_mul,ZT.toZ_eq small]
  ipra_close [one]

theorem gauge_mul_eq (a : Γ ⊢[PRAAx] valid p W m d)
    (w : Γ ⊢[PRAAx] isModLattice p W m one)
    (small : Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (ZT.ofNat one))
    (c : Γ ⊢[PRAAx] commutes Y W m) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (y : Γ ⊢[PRAAx] integralRect p Y m m) :
    Γ ⊢[PRAAx] valEq (gauge p W m d (matMul X Y m m m))
      (valAdd (gauge p W m d X) (gauge p W m d Y)) := by
  refine .andI ?_ (gauge_mul a c x y)
  ipra_cases gauge_measured a y as [inf,fin] with [a,w,small,c,x,y]
  · exact valLE_inf_right _ (valAdd_inf_right _ inf.andE₁)
  · have s := shift_of_depth a w small c y fin.andE₂.andE₁ fin.andE₂.andE₂
    exact valLE_trans (measured_le_of_matEq a
      (gauge_measured a (integralRect_matMul _ _ _ _ _ _ a.andE₁ x y))
      (measured_shift a s (gauge_measured a x)) (matEq_refl _ _ _))
      (valAdd_mono (valLE_refl _) fin.andE₁.andE₂)

#print axioms gauge_identity
#print axioms shift_of_depth
#print axioms gauge_mul_eq

end RationalLatticeDivisibility

namespace RationalCyclotomicLattice

theorem localValue_mul (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] action p U m h)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p h) (c : Γ ⊢[PRAAx] commutes Y (difference U m) m)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m) :
    Γ ⊢[PRAAx] valEq (localValue p U m h (matMul X Y m m m))
      (valAdd (localValue p U m h X) (localValue p U m h Y)) :=
  RationalLatticeDivisibility.gauge_mul_eq (valid_of_action hp a) (difference_lattice hp a)
    (difference_valuation hp a dim) c x y

#print axioms localValue_mul

end RationalCyclotomicLattice

end LeanProofs.IPRA.Analysis
