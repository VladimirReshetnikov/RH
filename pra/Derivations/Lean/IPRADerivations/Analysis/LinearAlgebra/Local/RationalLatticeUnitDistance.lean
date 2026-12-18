import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeDistance

/-!
# Small perturbations by integral units

If Q is close to I, every integer power is as close. Represent a
signed exponent by the difference of two natural numbers, and use
an integral inverse for the negative part.
-/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open Polynomials.Valuations
open RationalCyclicAction (power subst_power power_integral)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m d A X Y Q V M : PTm n}

theorem distance_inverse_le (a : Γ ⊢[PRAAx] valid p W m d) (q : Γ ⊢[PRAAx] unimodular p Q V m) :
    Γ ⊢[PRAAx] valLE (distance p W m d Q (identityMat m)) (distance p W m d V (identityMat m)) := by
  have b := integralRect_identityMat p m a.andE₁
  exact valLE_trans (distance_left a q.andE₂.andE₁ q.andE₁ b b q.andE₂.andE₁
    q.andE₂.andE₂.andE₂ (matMul_id_right _ _ _)) (distance_symm a b q.andE₂.andE₁).andE₁

theorem distance_inverse (a : Γ ⊢[PRAAx] valid p W m d) (q : Γ ⊢[PRAAx] unimodular p Q V m) :
    Γ ⊢[PRAAx] valEq (distance p W m d Q (identityMat m)) (distance p W m d V (identityMat m)) :=
  .andI (distance_inverse_le a q) (distance_inverse_le a (unimodular_symm _ _ _ _ q))

theorem distance_times (a : Γ ⊢[PRAAx] valid p W m d) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (y : Γ ⊢[PRAAx] integralRect p Y m m) :
    Γ ⊢[PRAAx] valLE (distance p W m d Y (identityMat m))
      (distance p W m d (matMul X Y m m m) X) :=
  distance_left a x y (integralRect_identityMat _ _ a.andE₁)
    (integralRect_matMul _ _ _ _ _ _ a.andE₁ x y) x (matEq_refl _ _ _) (matMul_id_right _ _ _)

theorem distance_product (a : Γ ⊢[PRAAx] valid p W m d) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (hx : Γ ⊢[PRAAx] valLE M (distance p W m d X (identityMat m)))
    (hy : Γ ⊢[PRAAx] valLE M (distance p W m d Y (identityMat m))) :
    Γ ⊢[PRAAx] valLE M (distance p W m d (matMul X Y m m m) (identityMat m)) := by
  have b := integralRect_identityMat p m a.andE₁
  exact valLE_trans (valLE_min (valLE_trans hy (distance_times a x y))
    (valLE_trans hx (distance_symm a x b).andE₁))
    (distance_triangle a (integralRect_matMul _ _ _ _ _ _ a.andE₁ x y) b x)

def signedPower (Q V m k l : PTm n) := matMul (power Q m k) (power V m l) m m m
ipra_subst signedPower [subst_matMul,subst_power]

theorem signedPower_integral (k l : PTm n) (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (q : Γ ⊢[PRAAx] unimodular p Q V m) :
    Γ ⊢[PRAAx] integralRect p (signedPower Q V m k l) m m :=
  integralRect_matMul _ _ _ _ _ _ hp (power_integral _ _ _ _ hp q.andE₁)
    (power_integral _ _ _ _ hp q.andE₂.andE₁)

theorem distance_signedPower (k l : PTm n) (a : Γ ⊢[PRAAx] valid p W m d)
    (q : Γ ⊢[PRAAx] unimodular p Q V m) :
    Γ ⊢[PRAAx] valLE (distance p W m d Q (identityMat m))
      (distance p W m d (signedPower Q V m k l) (identityMat m)) := by
  have x := power_integral _ _ _ k a.andE₁ q.andE₁
  have y := power_integral _ _ _ l a.andE₁ q.andE₂.andE₁
  exact distance_product a x y (power_distance a q.andE₁ x (matEq_refl _ _ _))
    (valLE_trans (distance_inverse_le a q) (power_distance a q.andE₂.andE₁ y (matEq_refl _ _ _)))

#print axioms distance_inverse_le
#print axioms distance_inverse
#print axioms distance_times
#print axioms distance_product
#print axioms signedPower_integral
#print axioms distance_signedPower

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
