import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialMatrix
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedColumns

/-! # Local weights on dot products of polynomial columns

The multipliers of the two columns multiply under convolution and
remain fixed through the sum. This also controls polynomial matrix
products when only a suffix of the right factor has a local bound. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalWeightedDot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalArithmetic (multiply subst_multiply guard_congr add_guard)
open RationalDivision (multiply_one_left)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail tailColumns tailRow)
open RationalNormalForm (wellFormed normalize_well_formed normalize_fixed_point)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup added_lookup)
open RationalPolynomialDot (dot dot_zero dot_succ subst_dot)
open RationalPolynomialMatrix (product lookup subst_product)
open RationalWeightedConvolution (convolution)
open RationalWeightedLocal (weighted subst_weighted coefficients subst_coefficients congr empty)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b P Q d i j h u r s k t : PTm n}

def column (p a P h d i : PTm n) := Fm.all (lt (var 0) (Syn.shift h) ⟶
  coefficients (Syn.shift p) (Syn.shift a) (cell (Syn.shift P) (var 0) (Syn.shift i))
    (succ (Syn.shift d)))

ipra_subst column [Syn.shift_subst,Syn.subst_shift,subst_coefficients,subst_cell]

theorem column_at (src : Γ ⊢[PRAAx] column p a P h d i) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] coefficients p a (cell P t i) (succ d) := by
  ipra_elim src at t with [ht] using [column,subst_coefficients,subst_cell]

theorem weighted_entry (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] column p a P h d i) (right : Γ ⊢[PRAAx] column p b Q h d j)
    (hu : Γ ⊢[PRAAx] lt u (succ (d+d))) :
    Γ ⊢[PRAAx] weighted p (multiply a b) (entry (dot P Q d i j h) u) := by
  ipra_induct_upto h using [subst_weighted,subst_multiply,subst_dot,subst_entry]
  · exact congr _ (.eqRefl _) ((entry_congr (dot_zero _ _ _ _ _) (.eqRefl _)).eqTrans
      (zeros_lookup _ _ hu)) (empty _ _ hp)
  · ipra_step [ih,ht] with [hp,left,right,hu]
      using [subst_prime,subst_column,subst_weighted,subst_multiply,subst_dot,subst_entry]
    have prod := convolution _ _ _ _ _ _ _ _ hp (column_at left ht) (column_at right ht)
      (Common.le_of_lt_succ hu)
    exact congr _ (.eqRefl _) ((entry_congr (dot_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (added_lookup _ _ _ _ hu)) (RationalWeightedLocal.sum _ _ _ _ hp ih prod)

theorem weighted_dot (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] column p a P h d i) (right : Γ ⊢[PRAAx] column p b Q h d j) :
    Γ ⊢[PRAAx] coefficients p (multiply a b) (dot P Q d i j h) (succ (d+d)) := by
  unfold coefficients
  ipra_enter [hu] with [hp,left,right] using [subst_prime,subst_column,subst_dot,subst_multiply]
  exact weighted_entry hp left right hu

theorem dot_well_formed (P Q i j h : PTm n) (hu : Γ ⊢[PRAAx] lt u (succ (d+d))) :
    Γ ⊢[PRAAx] wellFormed (entry (dot P Q d i j h) u) := by
  ipra_cases zero_or_succ h as [z,pos] with [hu]
  · ipra_rw [z,dot_zero] using [RationalNormalForm.subst_wellFormed,subst_entry,subst_dot]
    exact guard_congr (zeros_lookup _ _ hu) (normalize_well_formed _ _ (le_refl one))
  · ipra_rw [pos,dot_succ] using [RationalNormalForm.subst_wellFormed,subst_entry,subst_dot]
    exact guard_congr (added_lookup _ _ _ _ hu) (add_guard _ _)

theorem integral_dot (hp : Γ ⊢[PRAAx] prime p) (inv : Γ ⊢[PRAAx] multiply a b ≐ scalarOne)
    (left : Γ ⊢[PRAAx] column p a P h d i) (right : Γ ⊢[PRAAx] column p b Q h d j) :
    Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p (dot P Q d i j h) (succ (d+d)) := by
  unfold RationalIntegralBuffers.coefficients
  ipra_enter [hu] with [hp,inv,left,right] using [subst_prime,subst_column,subst_dot,
    subst_multiply,subst_scalarOne]
  refine RationalIntegralBuffers.transfer _ (Prf.eqSymm ?_) (weighted_entry hp left right hu)
  exact (multiply_congr inv (.eqRefl _)).eqTrans
    ((multiply_one_left _).eqTrans (normalize_fixed_point _ (dot_well_formed _ _ _ _ _ hu)))

theorem tail_column (src : Γ ⊢[PRAAx] weightedTail p b Q s k t d)
    (hj : Γ ⊢[PRAAx] lt j t) (hk : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] column p b Q s d j := by
  unfold column
  ipra_enter [hi] with [src,hj,hk] using [subst_weightedTail,subst_coefficients,subst_cell]
  exact weighted_at src hi hj hk

theorem transpose_column (src : Γ ⊢[PRAAx] weightedTail p a P r zero s d)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] column p a (transpose P r s) s d i := by
  unfold column
  ipra_enter [hj] with [src,hi] using [subst_weightedTail,subst_coefficients,subst_cell,subst_transpose]
  ipra_rw [transpose_lookup _ _ _ _ _ hj hi] using [subst_coefficients]
  exact weighted_at src hi hj (zero_le _)

theorem product_tail (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] weightedTail p a P r zero s d)
    (right : Γ ⊢[PRAAx] weightedTail p b Q s k t d) :
    Γ ⊢[PRAAx] weightedTail p (multiply a b) (product P Q d r s t) r k t (d+d) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,hk] with [hp,left,right] using [subst_prime,subst_weightedTail,subst_cell,
    subst_coefficients,subst_product,subst_multiply]
  ipra_rw [lookup _ _ _ _ _ _ _ _ hi hj] using [subst_coefficients]
  exact weighted_dot hp (transpose_column left hi) (tail_column right hj hk)

theorem integral_tail (hp : Γ ⊢[PRAAx] prime p) (inv : Γ ⊢[PRAAx] multiply a b ≐ scalarOne)
    (left : Γ ⊢[PRAAx] weightedTail p a P r zero s d)
    (right : Γ ⊢[PRAAx] weightedTail p b Q s k t d) :
    Γ ⊢[PRAAx] tailColumns p (product P Q d r s t) r k t (d+d) := by
  unfold tailColumns tailRow
  ipra_enter [hi,hj,hk] with [hp,inv,left,right] using [subst_prime,subst_weightedTail,subst_cell,
    RationalIntegralBuffers.subst_coefficients,subst_product,subst_multiply,subst_scalarOne]
  ipra_rw [lookup _ _ _ _ _ _ _ _ hi hj] using [RationalIntegralBuffers.subst_coefficients]
  exact integral_dot hp inv (transpose_column left hi) (tail_column right hj hk)

theorem transpose_tail (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] weightedTail p a P r zero s d)
    (right : Γ ⊢[PRAAx] weightedTail p b (transpose Q t s) s k t d) :
    Γ ⊢[PRAAx] weightedTail p (multiply a b)
      (transpose (product Q (transpose P r s) d t s r) t r) r k t (d+d) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,hk] with [hp,left,right] using [subst_prime,subst_weightedTail,subst_cell,
    subst_coefficients,subst_product,subst_multiply,subst_transpose]
  ipra_rw [transpose_lookup _ _ _ _ _ hi hj,lookup _ _ _ _ _ _ _ _ hj hi,
    multiply_commutative] using [subst_coefficients]
  exact weighted_dot hp (tail_column right hj hk) (transpose_column left hi)

theorem integral_transpose_tail (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] multiply a b ≐ scalarOne)
    (left : Γ ⊢[PRAAx] weightedTail p a P r zero s d)
    (right : Γ ⊢[PRAAx] weightedTail p b (transpose Q t s) s k t d) :
    Γ ⊢[PRAAx] tailColumns p (transpose (product Q (transpose P r s) d t s r) t r) r k t (d+d) := by
  unfold tailColumns tailRow
  ipra_enter [hi,hj,hk] with [hp,inv,left,right] using [subst_prime,subst_weightedTail,subst_cell,
    RationalIntegralBuffers.subst_coefficients,subst_product,subst_multiply,subst_scalarOne,subst_transpose]
  ipra_rw [transpose_lookup _ _ _ _ _ hi hj,lookup _ _ _ _ _ _ _ _ hj hi]
    using [RationalIntegralBuffers.subst_coefficients]
  exact integral_dot hp ((multiply_commutative _ _).eqTrans inv) (tail_column right hj hk)
    (transpose_column left hi)

#print axioms weighted_dot
#print axioms product_tail
#print axioms integral_tail
#print axioms transpose_tail
#print axioms integral_transpose_tail

end LeanProofs.IPRA.Analysis.RationalWeightedDot
