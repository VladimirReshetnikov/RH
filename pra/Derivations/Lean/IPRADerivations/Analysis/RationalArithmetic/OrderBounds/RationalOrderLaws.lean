import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # Order laws for signed rational codes

Transport inequalities along equality of represented values, compare positive
products and reciprocals, and recover the order on embedded natural numbers.
All comparisons are derivations in the object theory.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalOrderLaws

open_ipra
open LeanProofs.IPRA (one)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalSyntheticBounds (natCode natCode_represents add_monotone)
open RationalAlgebra
  (multiply_congr multiply_commutative multiply_associative multiply_monotone₂ positive_product)
open RationalArgmin
  (rationalLE rationalEq rationalLE_congr reflexive transitive antisymm eq_le denominator_positive)
open RationalArithmetic
  (add multiply negative represents order_of_representations multiply_monotone)
open RationalDivision
  (subtract reciprocal positive rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode
   rationalEq_add_zero_right subtract_self add_subtract_cancel_left multiply_zero_right multiply_one_left
   multiply_reciprocal_left reciprocal_represents reciprocal_nonzero positive_nonzero)
open RationalGaussianEmbedding (scalarZero)
open RationalNonzero (nonzero_of_rationalEq nonzero_or_rationalEq_zero not_nonzero_of_rationalEq_zero)
open RationalPrimeValuation (nonzero nonzero_left nonzero_multiply)
open RationalRepresentationOrder
  (nonneg_num_of_rationalLE_zero rationalLE_zero_of_nonneg_num rationalEq_zero_of_num_eq)
open RationalRepresentations (represents_self represents_multiply)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rationalLE_of_rationalEq_left {a a' b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hb : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a' b :=
  transitive (eq_le ha.eqSymm) hb

theorem rationalLE_of_rationalEq_right {a b b' : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b b') (ha : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a b' :=
  transitive ha (eq_le hb)

theorem rationalLE_of_rationalEq {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hb : Γ ⊢[PRAAx] rationalEq b b')
    (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a' b' :=
  rationalLE_of_rationalEq_right hb (rationalLE_of_rationalEq_left ha h)

theorem rationalLE_add_nonneg {a b c d : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE a b) (hc : Γ ⊢[PRAAx] rationalLE c d) :
    Γ ⊢[PRAAx] rationalLE (add a c) (add b d) :=
  add_monotone a b c d ha hc

theorem rationalLE_mul_nonneg {a b c d : PTm n}
    (ha0 : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (hc0 : Γ ⊢[PRAAx] rationalLE scalarZero c)
    (ha : Γ ⊢[PRAAx] rationalLE a b) (hc : Γ ⊢[PRAAx] rationalLE c d) :
    Γ ⊢[PRAAx] rationalLE (multiply a c) (multiply b d) :=
  multiply_monotone₂ a c b d (nonneg_num_of_rationalLE_zero hc0)
    (nonneg_num_of_rationalLE_zero (transitive ha0 ha)) ha hc

private theorem sq_nonneg_zt (u : ZT n) : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (u * u) := by
  apply zle_of_toZ (zabs u * zabs u)
  rw [Foundations.GapDecision.zabs_sq, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero,
    _root_.zero_add]

/-- Every rational square `a * a` is nonnegative (`0 ≤ a * a`). -/
theorem sq_nonneg (a : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (multiply a a) := by
  have hr : Γ ⊢[PRAAx] represents (multiply a a) (numeratorOf a * numeratorOf a)
      (denominatorOf a * denominatorOf a) :=
    represents_multiply a a _ _ _ _ (represents_self a) (represents_self a)
  refine order_of_representations scalarZero (multiply a a) (ZT.ofNat zero)
    (numeratorOf a * numeratorOf a) one (denominatorOf a * denominatorOf a)
    (natCode_represents zero) hr (le_refl one)
    (positive_product (denominator_positive a) (denominator_positive a)) ?_
  have hs := sq_nonneg_zt (Γ := Γ) (numeratorOf a)
  ipra_zle 1 * zsl hs

theorem sq_le_zero_implies_eq_zero {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (multiply a a) scalarZero) :
    Γ ⊢[PRAAx] rationalEq a scalarZero := by
  have hz := antisymm h (sq_nonneg a)
  refine .orE (nonzero_or_rationalEq_zero a) ?_ Prf.hyp0
  exact not_nonzero_of_rationalEq_zero hz.wk (nonzero_multiply Prf.hyp0 Prf.hyp0)

theorem le_of_natCode_le {r m : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (natCode r) (natCode m)) : Γ ⊢[PRAAx] le r m :=
  le_congr (LeanProofs.IPRA.one_mul r) (Common.mul_one_right m)
    (GaussianRationalMetric.comparison_to_cleared _ _ r m one one
      (natCode_represents r) (natCode_represents m) h)

theorem natCode_inj {r m : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (natCode r) (natCode m)) : Γ ⊢[PRAAx] r ≐ m :=
  le_antisymm (le_of_natCode_le (eq_le h)) (le_of_natCode_le (eq_le (rationalEq_symm h)))

theorem product_nonneg {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hb : Γ ⊢[PRAAx] rationalLE scalarZero b) :
    Γ ⊢[PRAAx] rationalLE scalarZero (multiply a b) :=
  RationalOppositeSignProduct.multiply_nonneg a b ha hb

theorem positive_nonneg {a : PTm n} (h : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] rationalLE scalarZero a :=
  rationalLE_zero_of_nonneg_num (le_of_lt h)

theorem positive_of_nonzero_nonneg {a : PTm n}
    (hnz : Γ ⊢[PRAAx] nonzero a) (hnn : Γ ⊢[PRAAx] rationalLE scalarZero a) :
    Γ ⊢[PRAAx] positive a :=
  .orE (lt_or_eq_of_le (nonneg_num_of_rationalLE_zero hnn)) Prf.hyp0
    (not_nonzero_of_rationalEq_zero (rationalEq_zero_of_num_eq Prf.hyp0) hnz.wk)

theorem positive_reciprocal {a : PTm n} (h : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] positive (reciprocal a) := by
  have hnz := positive_nonzero h
  refine positive_of_nonzero_nonneg (reciprocal_nonzero a hnz)
    (RationalOppositeSignProduct.nonnegative_of_representation _ _ _
      (positive_product hnz hnz) (reciprocal_represents a hnz) ?_)
  let d := denominatorOf a
  let u := numeratorOf a
  change Γ ⊢[PRAAx] le (d * u.neg + zero * u.pos) (d * u.pos + zero * u.neg)
  have hu : Γ ⊢[PRAAx] le u.neg u.pos := le_of_lt h
  ipra_le 𝔞 d * sl hu

theorem positive_mul {a b : PTm n} (ha : Γ ⊢[PRAAx] positive a) (hb : Γ ⊢[PRAAx] positive b) :
    Γ ⊢[PRAAx] positive (multiply a b) :=
  positive_of_nonzero_nonneg
    (nonzero_multiply (positive_nonzero ha) (positive_nonzero hb))
    (product_nonneg (positive_nonneg ha) (positive_nonneg hb))

theorem cancel_positive_rationalLE {k x y : PTm n}
    (hk : Γ ⊢[PRAAx] positive k)
    (h : Γ ⊢[PRAAx] rationalLE (multiply k x) (multiply k y)) :
    Γ ⊢[PRAAx] rationalLE x y := by
  have cancel (u : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply (reciprocal k) (multiply k u)) u := by
    refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode u)
    exact (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_reciprocal_left k (positive_nonzero hk)) (.eqRefl u)).eqTrans
        (multiply_one_left u))
  exact rationalLE_of_rationalEq (cancel x) (cancel y)
    (multiply_monotone _ _ _ (le_of_lt (positive_reciprocal hk)) h)

theorem not_positive_of_le_zero {a : PTm n} {φ : Fm PTm n}
    (hle : Γ ⊢[PRAAx] rationalLE a scalarZero) (hp : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] φ :=
  not_nonzero_of_rationalEq_zero (antisymm hle (positive_nonneg hp)) (positive_nonzero hp)

theorem not_positive_of_rationalEq_zero {a : PTm n} {φ : Fm PTm n}
    (hz : Γ ⊢[PRAAx] rationalEq a scalarZero) (hp : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] φ :=
  not_nonzero_of_rationalEq_zero hz (positive_nonzero hp)

theorem positive_of_rationalEq {a b : PTm n}
    (ha : Γ ⊢[PRAAx] positive a) (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] positive b :=
  positive_of_nonzero_nonneg (nonzero_of_rationalEq (positive_nonzero ha) (rationalEq_symm h))
    (transitive (positive_nonneg ha) (eq_le h))

theorem positive_of_le_pos {a b : PTm n}
    (ha : Γ ⊢[PRAAx] positive a) (hle : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] positive b :=
  .orE (RationalNonzero.nonzero_or_rationalEq_zero b)
    (positive_of_nonzero_nonneg Prf.hyp0 (transitive (positive_nonneg ha) hle).wk)
    (not_positive_of_le_zero (transitive hle.wk (eq_le Prf.hyp0)) ha.wk)

theorem positive_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b)
    (ha : Γ ⊢[PRAAx] positive a) : Γ ⊢[PRAAx] positive b :=
  positive_of_rationalEq ha (rationalEq_of_eq h)

theorem positive_square_of_nonzero {a : PTm n} (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] positive (multiply a a) :=
  positive_of_nonzero_nonneg (nonzero_multiply ha ha) (sq_nonneg a)

theorem positive_left_of_mul_pos {a b : PTm n}
    (hab : Γ ⊢[PRAAx] positive (multiply a b)) (hb : Γ ⊢[PRAAx] positive b) :
    Γ ⊢[PRAAx] positive a :=
  positive_of_nonzero_nonneg (nonzero_left (positive_nonzero hab))
    (cancel_positive_rationalLE hb
      (rationalLE_congr (multiply_zero_right b).eqSymm (multiply_commutative a b)
        (positive_nonneg hab)))

theorem positive_right_of_mul_pos {a b : PTm n}
    (hab : Γ ⊢[PRAAx] positive (multiply a b)) (ha : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] positive b :=
  positive_left_of_mul_pos (positive_congr (multiply_commutative a b) hab) ha

theorem rationalLE_mul_pos_left {c a b : PTm n}
    (hc : Γ ⊢[PRAAx] positive c) (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE (multiply c a) (multiply c b) :=
  RationalArithmetic.multiply_monotone c a b (le_of_lt hc) h

theorem rationalLE_of_add_nonneg {a b d : PTm n}
    (hd : Γ ⊢[PRAAx] rationalLE scalarZero d) (heq : Γ ⊢[PRAAx] rationalEq (add a d) b) :
    Γ ⊢[PRAAx] rationalLE a b :=
  rationalLE_of_rationalEq (rationalEq_add_zero_right a) heq (rationalLE_add_nonneg (reflexive a) hd)

theorem diff_nonneg {a b : PTm n} (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE scalarZero (subtract b a) :=
  rationalLE_congr (subtract_self a) (.eqRefl _) (add_monotone a b _ _ h (reflexive (negative a)))

theorem diff_nonpos {a b : PTm n} (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE (subtract a b) scalarZero :=
  rationalLE_congr (.eqRefl _) (subtract_self b) (add_monotone a b _ _ h (reflexive (negative b)))

theorem rationalLE_iff_zero_le_subtract (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (rationalLE a b) (rationalLE scalarZero (subtract b a)) := by
  refine .andI (.impI (diff_nonneg Prf.hyp0)) (.impI ?_)
  exact rationalLE_of_add_nonneg (d := subtract b a) Prf.hyp0
    (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel_left a b)) (rationalEq_recode b))

/-- A nonnegative representative of the difference witnesses the order. -/
theorem le_right_of_zero_le_sub_left {a b d : PTm n}
    (hd : Γ ⊢[PRAAx] rationalEq d (add a (negative b)))
    (h0 : Γ ⊢[PRAAx] rationalLE scalarZero d) :
    Γ ⊢[PRAAx] rationalLE b a :=
  (rationalLE_iff_zero_le_subtract b a).iffMpr (rationalLE_of_rationalEq_right hd h0)

#print axioms sq_le_zero_implies_eq_zero
#print axioms rationalLE_iff_zero_le_subtract
#print axioms cancel_positive_rationalLE
#print axioms sq_nonneg
#print axioms natCode_inj

end LeanProofs.IPRA.Analysis.RationalOrderLaws
