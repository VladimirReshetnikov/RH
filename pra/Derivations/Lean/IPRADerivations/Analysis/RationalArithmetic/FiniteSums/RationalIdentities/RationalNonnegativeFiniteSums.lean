import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOppositeSignProduct

/-! Finite rational sums of nonnegative rows and their prefix order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNonnegativeFiniteSums

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode add_monotone)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE reflexive transitive)
open RationalConvexSecants (nonnegative)
open RationalFiniteSum (sum sum_well_formed)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalSumConstants (sum_nat_codes)
open RationalSumSegments (sum_congr split)
open RationalReciprocalPowerTail (add_zero_right)
open RationalArithmetic (add multiply order_of_representations)
open GaussianRationalFiniteProduct (offset_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst nonnegativeRows [Syn.subst_shift,Syn.shift_subst,nonnegative,subst_rationalLE,
  GaussianRationalSyntheticBounds.subst_natCode]

theorem nonnegativeRows_prefix {f : PTm 2} {k m x : PTm n}
    (hk : Γ ⊢[PRAAx] le k m) (hNN : Γ ⊢[PRAAx] nonnegativeRows f m x) :
    Γ ⊢[PRAAx] nonnegativeRows f k x := by
  unfold nonnegativeRows
  ipra_enter [hi] with [hk]
  exact hNN.allOpen.wk.impE (lt_of_lt_of_le hi hk)

theorem row_nonnegative {f : PTm 2} {i N x : PTm n}
    (rows : Γ ⊢[PRAAx] nonnegativeRows f N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] nonnegative (inst2 f i x) := by
  ipra_elims rows at [i] with [hi] using [nonnegative, subst_rationalLE, subst_natCode, subst_inst2]

theorem sum_nonnegative (f : PTm 2) (N x : PTm n) (rows : Γ ⊢[PRAAx] nonnegativeRows f N x) :
    Γ ⊢[PRAAx] nonnegative (sum f N x) := by
  let zeroBody : PTm 2 := natCode (var 1)
  have zeroRead : Γ ⊢[PRAAx] sum zeroBody N zero ≐ natCode zero :=
    (sum_nat_codes (var 1) N zero).eqTrans (natCode_congr ((sum_const_param N zero).eqTrans (mul_zero _)))
  have order : Γ ⊢[PRAAx] rationalLE (sum zeroBody N zero) (sum f N x) := by
    ipra_qsum_congr [hi]
    have read := Prf.impE rows.allOpen.wk hi
    simpa only [RationalFiniteSum.term, zeroBody, inst2, subst_natCode, Syn.subst_var,
      Matrix.cons_val_one, Matrix.cons_val_zero, Syn.shift, nonnegative] using read
  exact rationalLE_congr zeroRead (.eqRefl _) order

/-- A prefix of a finite positive-row fold is bounded by the full fold. -/
theorem prefix_le (f : PTm 2) (D X x : PTm n) (hD : Γ ⊢[PRAAx] le D X)
    (rows : Γ ⊢[PRAAx] nonnegativeRows f X x) :
    Γ ⊢[PRAAx] rationalLE (sum f D x) (sum f X x) := by
  let L := monus X D
  let tail := sum (offB f) L (pairT D x)
  have endpoint := eq_add_of_le hD
  have rest : Γ ⊢[PRAAx] nonnegative tail := by
    apply sum_nonnegative
    unfold nonnegativeRows
    ipra_enter [hi] with [endpoint, rows] using [L, subst_pairT, subst_nonnegativeRows]
    have index := le_congr (add_succ (Syn.shift D) (var 0)) endpoint.eqSymm
      (add_le_add_left (Syn.shift D) hi)
    exact rationalLE_congr (.eqRefl _) (offset_at f _ _ _).eqSymm (row_nonnegative rows index)
  have combined : Γ ⊢[PRAAx] sum f X x ≐ add (sum f D x) tail :=
    (sum_congr f endpoint (.eqRefl _)).eqTrans (split f D L x)
  exact rationalLE_congr (add_zero_right _ (sum_well_formed _ _ _)) combined.eqSymm
    (add_monotone _ _ _ _ (reflexive (sum f D x)) rest)

/-- Nonnegative rational values are closed under multiplication. -/
theorem product_nonnegative (a b : PTm n) (ha : Γ ⊢[PRAAx] nonnegative a)
    (hb : Γ ⊢[PRAAx] nonnegative b) : Γ ⊢[PRAAx] nonnegative (multiply a b) :=
  RationalOppositeSignProduct.multiply_nonneg a b ha hb

/-- Only the first summand has to be nonnegative. The second can be any code. -/
theorem le_add_of_nonnegative {u : PTm n} (hu : Γ ⊢[PRAAx] nonnegative u) (v : PTm n) :
    Γ ⊢[PRAAx] rationalLE v (add u v) := by
  refine transitive ?_ (add_monotone _ _ _ _ hu (reflexive v))
  have raw := RationalRepresentations.represents_self (Γ := Γ) v
  have added := RationalRepresentations.represents_add _ _ _ _ _ _
    (GaussianRationalSyntheticBounds.natCode_represents zero) raw
  have hD := RationalArgmin.denominator_positive (Γ := Γ) v
  refine order_of_representations _ _ _ _ _ _ raw added hD
    (RationalAlgebra.positive_product (le_refl one) hD) ?_
  ipra_zle 0

/-- Any contiguous segment of a finite nonnegative fold is bounded
by the full fold, including a segment that starts beyond index zero. -/
theorem segment_le (f : PTm 2) (a L N x : PTm n) (inside : Γ ⊢[PRAAx] le (a+L) N)
    (rows : Γ ⊢[PRAAx] nonnegativeRows f N x) :
    Γ ⊢[PRAAx] rationalLE (sum (offB f) L (pairT a x)) (sum f N x) := by
  let part := sum (offB f) L (pairT a x)
  have start := le_trans (le_add_right a L) inside
  have included := le_add_of_nonnegative (sum_nonnegative f a x (nonnegativeRows_prefix start rows)) part
  exact transitive (rationalLE_congr (.eqRefl _) (split f a L x).eqSymm included)
    (prefix_le f (a+L) N x inside rows)

/-- Each literal entry is bounded by the finite sum of nonnegative entries. -/
theorem entry_le_sum (f : PTm 2) (i N x : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (rows : Γ ⊢[PRAAx] nonnegativeRows f N x) :
    Γ ⊢[PRAAx] rationalLE (inst2 f i x) (sum f N x) := by
  have before := sum_nonnegative f i x (nonnegativeRows_prefix (le_of_lt hi) rows)
  have added := le_add_of_nonnegative before (inst2 f i x)
  exact transitive (rationalLE_congr (.eqRefl _) (RationalFiniteSum.sum_succ f i x).eqSymm added)
    (prefix_le f (succ i) N x hi rows)

#print axioms sum_nonnegative
#print axioms prefix_le
#print axioms segment_le
#print axioms entry_le_sum
#print axioms product_nonnegative

end LeanProofs.IPRA.Analysis.RationalNonnegativeFiniteSums
