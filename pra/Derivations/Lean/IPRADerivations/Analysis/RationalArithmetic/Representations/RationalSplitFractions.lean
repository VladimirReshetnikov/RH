import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentations

/-! # Clearing three rational factors with independent denominators -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitFractions

open_ipra
open GaussianRationalMetric (comparison_to_cleared)
open RationalArgmin (rationalEq rationalLE eq_le transitive)
open RationalArithmetic (multiply represents)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h a c y A C Y Z P Q K R : PTm n}

private theorem product_represents (A C Y : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hQ : Γ ⊢[PRAAx] le one Q) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] represents
      (multiply (multiply (normalize (ZT.ofNat A) P) (normalize (ZT.ofNat C) Q))
        (normalize (ZT.ofNat Y) K)) (ZT.ofNat (A*C*Y)) (P*Q*K) := by
  have ac := represents_multiply _ _ _ _ _ _ (normalize_preserves_value (ZT.ofNat A) P hP)
    (normalize_preserves_value (ZT.ofNat C) Q hQ)
  refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (represents_multiply _ _ _ _ _ _ ac (normalize_preserves_value (ZT.ofNat Y) K hK))
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul]

theorem split_le
    (hP : Γ ⊢[PRAAx] le one P) (hQ : Γ ⊢[PRAAx] le one Q)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R)
    (split : Γ ⊢[PRAAx] rationalEq h (multiply (multiply a c) y))
    (ha : Γ ⊢[PRAAx] rationalEq a (normalize (ZT.ofNat A) P))
    (hc : Γ ⊢[PRAAx] rationalEq c (normalize (ZT.ofNat C) Q))
    (hy : Γ ⊢[PRAAx] rationalEq y (normalize (ZT.ofNat Y) K))
    (hz : Γ ⊢[PRAAx] rationalLE h (normalize (ZT.ofNat Z) R)) :
    Γ ⊢[PRAAx] le (A*C*Y*R) (Z*(P*Q*K)) := by
  have prod := rationalEq_trans split (rationalEq_multiply_congr (rationalEq_multiply_congr ha hc) hy)
  exact le_congr (mul_comm _ _) (.eqRefl _)
    (comparison_to_cleared _ _ (A*C*Y) Z (P*Q*K) R (product_represents A C Y hP hQ hK)
      (normalize_preserves_value _ _ hR) (transitive (eq_le (rationalEq_symm prod)) hz))

theorem split_eq
    (hP : Γ ⊢[PRAAx] le one P) (hQ : Γ ⊢[PRAAx] le one Q)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R)
    (split : Γ ⊢[PRAAx] rationalEq h (multiply (multiply a c) y))
    (ha : Γ ⊢[PRAAx] rationalEq a (normalize (ZT.ofNat A) P))
    (hc : Γ ⊢[PRAAx] rationalEq c (normalize (ZT.ofNat C) Q))
    (hy : Γ ⊢[PRAAx] rationalEq y (normalize (ZT.ofNat Y) K))
    (hz : Γ ⊢[PRAAx] rationalEq h (normalize (ZT.ofNat Z) R)) :
    Γ ⊢[PRAAx] Z*(P*Q*K) ≐ A*C*Y*R := by
  refine le_antisymm ?_ (split_le hP hQ hK hR split ha hc hy (eq_le hz))
  have prod := rationalEq_trans split (rationalEq_multiply_congr (rationalEq_multiply_congr ha hc) hy)
  exact le_congr (mul_comm _ _) (.eqRefl _)
    (comparison_to_cleared _ _ Z (A*C*Y) R (P*Q*K) (normalize_preserves_value _ _ hR)
      (product_represents A C Y hP hQ hK) (transitive (eq_le (rationalEq_symm hz)) (eq_le prod)))

#print axioms split_le
#print axioms split_eq

end LeanProofs.IPRA.Analysis.RationalSplitFractions
