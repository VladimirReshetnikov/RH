import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProjectedConstants

/-! # Clearing the signed scale of a projected Newton constant

The first odd coefficient can be read directly. For the next two we
read twice the coefficient, carrying the extra factor to the integer
side of the equality without dividing the supplied numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArithmetic (multiply represents)
open RationalDivision (rationalEq_of_eq)
open RationalIntegerNormalization (integerCode)
open RationalRepresentationOrder (zt_eq_of_rationalEq_repr)
open RationalRepresentations (represents_multiply)
open RationalSignedInteger (represents_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m q D T : PTm n} {K U t : ZT n}

theorem clear_constant_unscaled
    (hc : Γ ⊢[PRAAx] multiply (scale N m) q ≐ integerCode K)
    (hu : Γ ⊢[PRAAx] represents q U D) :
    Γ ⊢[PRAAx] ZT.eq ((-ZT.ofNat (denominator N m)) * U) (ZT.ofNat D * K) := by
  have h := represents_multiply _ _ _ _ _ _ (represents_one (-ZT.ofNat (denominator N m))) hu
  ipra_lc ZT.toZ_eq (zt_eq_of_rationalEq_repr h (represents_one K) (rationalEq_of_eq hc))

theorem clear_constant
    (hc : Γ ⊢[PRAAx] multiply (scale N m) q ≐ integerCode K)
    (ht : Γ ⊢[PRAAx] represents T t one)
    (hu : Γ ⊢[PRAAx] represents (multiply T q) U D) :
    Γ ⊢[PRAAx] ZT.eq ((-ZT.ofNat (denominator N m)) * U) (ZT.ofNat D * (t * K)) := by
  have e : Γ ⊢[PRAAx] multiply (scale N m) (multiply T q) ≐ multiply T (integerCode K) :=
    ipra_chain [← multiply_associative (scale N m) T q,
      multiply_congr (multiply_commutative (scale N m) T) (.eqRefl q),
      multiply_associative T (scale N m) q, multiply_congr (.eqRefl T) hc]
  have h := represents_multiply _ _ _ _ _ _ (represents_one (-ZT.ofNat (denominator N m))) hu
  have k := represents_multiply _ _ _ _ _ _ ht (represents_one K)
  ipra_lc ZT.toZ_eq (zt_eq_of_rationalEq_repr h k (rationalEq_of_eq e))

#print axioms clear_constant_unscaled
#print axioms clear_constant

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
