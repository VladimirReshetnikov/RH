import IPRADerivations.Algebra.FiniteAlgebra.CyclicCauchy
import IPRADerivations.Algebra.FiniteAlgebra.CyclicPowerAdjoint
import IPRADerivations.Algebra.FiniteAlgebra.CyclicScaleReduction

/-! # Cyclic moments of powers of a skew element

For Xₖ = R Jᵏ put Hₖ = Xₖ* Xₖ. If J* = −J then Xₖ* Xₖ₊₂ = −Hₖ₊₁.
Cauchy–Schwarz therefore gives log-convexity of the constant coefficients
of the Hₖ, including when a coefficient vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open RationalAlgebra (minusOne negative_minus_multiply multiply_congr multiply_commutative
  multiply_negative negative_congr negative_involution)
open RationalArithmetic (multiply multiply_guard)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (scalarZero)
open RationalNormalForm (normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d J : PTm n}

def skewVector (d R J k : PTm n) := times d R (power d J k)
ipra_subst skewVector [subst_times,subst_power]

def skewMoment (d R J k : PTm n) :=
  times d (cyclicConjugate d (skewVector d R J k)) (skewVector d R J k)
ipra_subst skewMoment [subst_times,subst_cyclicConjugate,subst_skewVector]

theorem of_skewVector (Γ : List (Fm PTm n)) (d R J k : PTm n) :
    ofVector Γ d (skewVector d R J k) = ofVector Γ d R * ofVector Γ d (power d J k) := rfl

theorem of_skewVector_succ (Γ : List (Fm PTm n)) (d R J k : PTm n) :
    ofVector Γ d (skewVector d R J (succ k)) =
      ofVector Γ d (skewVector d R J k) * ofVector Γ d J := by
  rw [of_skewVector,of_power_succ,of_skewVector,_root_.mul_assoc]

theorem of_skewMoment (R J k : PTm n) (hd : Γ ⊢[PRAAx] le two d) :
    ofVector Γ d (skewMoment d R J k) =
      adjoint hd (ofVector Γ d (skewVector d R J k)) * ofVector Γ d (skewVector d R J k) := by
  unfold skewMoment
  rw [of_times,of_conjugate _ hd]

theorem skewMoment_zero (R J : PTm n) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] skewMoment d R J zero ≐ times d (cyclicConjugate d R) R := by
  refine product_eq Γ d ?_
  rw [of_conjugate _ hd,of_conjugate _ hd,of_skewVector,of_power_zero,_root_.mul_one]

theorem skewMoment_succ (R J k : PTm n) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] skewMoment d R J (succ k) ≐
      times d (skewMoment d R J k) (times d (cyclicConjugate d J) J) := by
  refine product_eq Γ d ?_
  rw [of_conjugate _ hd,of_skewVector_succ,map_mul,of_skewMoment _ _ _ hd,of_times,
    of_conjugate _ hd,_root_.mul_mul_mul_comm]

theorem of_skewMoment_of_skew (R k : PTm n) (hd : Γ ⊢[PRAAx] le two d)
    (hx : adjoint hd (ofVector Γ d J) = -ofVector Γ d J) :
    ofVector Γ d (skewMoment d R J k) =
      (adjoint hd (ofVector Γ d R) * ofVector Γ d R) *
        (ofVector Γ d (power d (rationalScale d minusOne (rationalBasis d zero)) k) *
          ofVector Γ d (power d J (k+k))) := by
  rw [of_skewMoment _ _ _ hd,of_skewVector,map_mul,adjoint_power_of_skew k hd hx,
    of_power_add,_root_.mul_mul_mul_comm]
  exact congrArg (adjoint hd (ofVector Γ d R) * ofVector Γ d R * ·) (_root_.mul_assoc ..)

theorem skewMoment_cross (R k : PTm n) (hd : Γ ⊢[PRAAx] le two d)
    (hx : adjoint hd (ofVector Γ d J) = -ofVector Γ d J) :
    Γ ⊢[PRAAx] times d (cyclicConjugate d (skewVector d R J k))
        (skewVector d R J (succ (succ k))) ≐
      rationalScale d minusOne (skewMoment d R J (succ k)) := by
  refine of_exact Γ d (reduce_product _ _ _ _) (reduce_scale _ _ _) ?_
  rw [of_times,of_neg,of_conjugate _ hd,of_skewMoment _ _ _ hd,of_skewVector_succ,
    of_skewVector_succ,map_mul,hx,_root_.mul_neg,_root_.neg_mul,_root_.neg_neg]
  rw [← _root_.mul_assoc (adjoint hd (ofVector Γ d (skewVector d R J k))),
    _root_.mul_right_comm (adjoint hd (ofVector Γ d (skewVector d R J k)))]

theorem skewMoment_nonnegative (R J k : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rationalLE scalarZero (entry (skewMoment d R J k) zero) :=
  cyclic_square_nonnegative (skewVector d R J k) hd

private theorem minus_square (a : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply minusOne a) (multiply minusOne a) ≐ multiply a a :=
  ipra_chain [← multiply_congr (negative_minus_multiply a) (negative_minus_multiply a),
    multiply_negative _ _, negative_congr ((multiply_commutative _ _).eqTrans (multiply_negative a a)),
    negative_involution _,normalize_fixed_point _ (multiply_guard _ _)]

theorem skewMoment_log_convex (R k : PTm n) (hd : Γ ⊢[PRAAx] le two d)
    (hx : adjoint hd (ofVector Γ d J) = -ofVector Γ d J) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (entry (skewMoment d R J (succ k)) zero) (entry (skewMoment d R J (succ k)) zero))
      (multiply (entry (skewMoment d R J k) zero) (entry (skewMoment d R J (succ (succ k))) zero)) := by
  have h1 := le_trans Common.one_le_two hd
  have h := cyclic_cauchy (skewVector d R J k) (skewVector d R J (succ (succ k))) h1
  have cross := (entry_congr (skewMoment_cross R k hd hx) (.eqRefl zero)).eqTrans
    (rational_scale_at d minusOne (skewMoment d R J (succ k)) zero h1)
  exact rationalLE_congr ((multiply_congr cross cross).eqTrans (minus_square _)) (.eqRefl _)
    h.andE₂.andE₂

#print axioms of_skewVector
#print axioms of_skewVector_succ
#print axioms of_skewMoment
#print axioms skewMoment_zero
#print axioms skewMoment_succ
#print axioms of_skewMoment_of_skew
#print axioms skewMoment_cross
#print axioms skewMoment_nonnegative
#print axioms skewMoment_log_convex

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
