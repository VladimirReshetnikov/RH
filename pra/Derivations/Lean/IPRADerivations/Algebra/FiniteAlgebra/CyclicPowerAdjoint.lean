import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingConjugation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingPowers

/-! # Products, negation and adjoints of cyclic powers

The exponent is an iPRA term. Induction on the packed codes allows
the base to be replaced by any representative of its class. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (minus_one_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d u X Y : PTm n}

theorem power_congr (k : PTm n) (h : ofVector Γ d X = ofVector Γ d Y) :
    Γ ⊢[PRAAx] power d X k ≐ power d Y k := by
  have e := (of_eq Γ d).mp h
  ipra_induct k using [subst_power]
  · exact (power_zero d X).eqTrans (power_zero d Y).eqSymm
  · ipra_step [ih] with [e] using [subst_power,subst_reduce]
    ipra_scope j _ Δ shifting [d,X,Y]
    refine ipra_chain [power_succ d' X' j, product_eq Δ d' ?_, ← power_succ d' Y' j]
    exact congrArg₂ (· * ·) (of_congr Δ d' ih) ((of_eq Δ d').mpr e)

theorem of_power_congr (k : PTm n) (h : ofVector Γ d X = ofVector Γ d Y) :
    ofVector Γ d (power d X k) = ofVector Γ d (power d Y k) :=
  of_congr Γ d (power_congr k h)

theorem power_times (d X Y k : PTm n) :
    Γ ⊢[PRAAx] power d (times d X Y) k ≐ times d (power d X k) (power d Y k) := by
  ipra_induct k using [subst_power,subst_times]
  · refine of_exact Γ d (reduce_power _ _ _) (reduce_product _ _ _ _) ?_
    change ofVector Γ d (power d (times d X Y) zero) =
      ofVector Γ d (power d X zero) * ofVector Γ d (power d Y zero)
    rw [of_power_zero,of_power_zero,of_power_zero,_root_.one_mul]
  · ipra_step [ih] using [subst_power,subst_times]
    ipra_scope j _ Δ shifting [d,X,Y]
    refine (power_succ d' (times d' X' Y') j).eqTrans (product_eq Δ d' ?_)
    refine (congrArg (· * ofVector Δ d' (times d' X' Y')) (of_congr Δ d' ih)).trans ?_
    exact (_root_.mul_mul_mul_comm (ofVector Δ d' (power d' X' j))
      (ofVector Δ d' (power d' Y' j)) (ofVector Δ d' X') (ofVector Δ d' Y')).trans
        (congrArg₂ (· * ·) (of_power_succ Δ d' X' j).symm (of_power_succ Δ d' Y' j).symm)

theorem of_power_times (Γ : List (Fm PTm n)) (d X Y k : PTm n) :
    ofVector Γ d (power d (times d X Y) k) =
      ofVector Γ d (power d X k) * ofVector Γ d (power d Y k) :=
  of_congr Γ d (power_times d X Y k)

theorem of_power_neg (Γ : List (Fm PTm n)) (d X k : PTm n) :
    ofVector Γ d (power d (rationalScale d minusOne X) k) =
      ofVector Γ d (power d (rationalScale d minusOne (rationalBasis d zero)) k) *
        ofVector Γ d (power d X k) := by
  rw [← of_power_times]
  apply of_power_congr
  rw [of_neg,of_times,of_neg,of_one,_root_.neg_one_mul]

theorem power_neg (d X k : PTm n) :
    Γ ⊢[PRAAx] power d (rationalScale d minusOne X) k ≐
      times d (power d (rationalScale d minusOne (rationalBasis d zero)) k) (power d X k) :=
  of_exact Γ d (reduce_power _ _ _) (reduce_product _ _ _ _) (of_power_neg Γ d X k)

theorem dilate_power (X k : PTm n) (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    Γ ⊢[PRAAx] dilate d u (power d X k) ≐ power d (dilate d u X) k := by
  ipra_induct k using [subst_dilate,subst_power]
  · ipra_rw [power_zero,power_zero,dilate_reduce,dilate_basis_zero hd hu]
      using [subst_dilate,subst_reduce]
  · ipra_step [ih] with [hd,hu] using [subst_power,subst_dilate,↓Gcd.subst_gcd]
    ipra_scope j _ Δ shifting [d,u,X]
    ipra_rw [power_succ,power_succ] using [subst_dilate]
    refine (dilate_product (power d' X' j) X' hd hu).eqTrans ?_
    exact product_eq Δ d' (congrArg (· * ofVector Δ d' (dilate d' u' X')) (of_congr Δ d' ih))

theorem dilation_power (X k : PTm n) (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    dilation hd hu (ofVector Γ d (power d X k)) = ofVector Γ d (power d (dilate d u X) k) :=
  (of_dilate _ hd hu).symm.trans (of_congr Γ d (dilate_power X k hd hu))

theorem adjoint_power (X k : PTm n) (hd : Γ ⊢[PRAAx] le two d) :
    adjoint hd (ofVector Γ d (power d X k)) = ofVector Γ d (power d (cyclicConjugate d X) k) := by
  have hu := minus_one_unit d (Common.pos_of_two_le hd)
  exact (dilation_power X k hd hu).trans
    (of_power_congr k ((of_dilate X hd hu).trans (of_conjugate X hd).symm))

theorem cyclic_conjugate_power (X k : PTm n) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] cyclicConjugate d (power d X k) ≐ power d (cyclicConjugate d X) k :=
  of_exact Γ d (reduce_cyclic_conjugate _ _) (reduce_power _ _ _)
    ((of_conjugate _ hd).trans (adjoint_power X k hd))

theorem adjoint_power_of_skew (k : PTm n) (hd : Γ ⊢[PRAAx] le two d)
    (hx : adjoint hd (ofVector Γ d X) = -ofVector Γ d X) :
    adjoint hd (ofVector Γ d (power d X k)) =
      ofVector Γ d (power d (rationalScale d minusOne (rationalBasis d zero)) k) *
        ofVector Γ d (power d X k) := by
  rw [adjoint_power X k hd, ← of_power_neg]
  exact of_power_congr k ((of_conjugate X hd).trans (hx.trans (of_neg Γ d X).symm))

#print axioms power_congr
#print axioms of_power_congr
#print axioms power_times
#print axioms of_power_times
#print axioms of_power_neg
#print axioms power_neg
#print axioms dilate_power
#print axioms dilation_power
#print axioms adjoint_power
#print axioms cyclic_conjugate_power
#print axioms adjoint_power_of_skew

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
