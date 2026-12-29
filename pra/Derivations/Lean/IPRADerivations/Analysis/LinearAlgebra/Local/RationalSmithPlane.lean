import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithSlices

/-! # Local image and quotient for a pair of matrices with small product

If XA vanishes to precision N+k, the first columns B of the inverse
left Smith transformation satisfy XB ≡ 0 to precision k. The remaining
rows U of the forward transformation satisfy UA ≡ 0 to precision N.
Visibility of A and X makes the cut proper. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalSmithCut

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockMatrices (subMat)
open RationalLocalDefect (matMul_subMat_cols matMul_subMat_rows matEq_subMat)
open RationalLocalSmith
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalPrimeSumFloor (subst_atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m A X N k r u : PTm n}

theorem transformed_product (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (h : Γ ⊢[PRAAx] bound p (matMul X A u m m) u m (ZT.ofNat k)) :
    Γ ⊢[PRAAx] bound p
      (matMul (matMul X (smithLinv p A m m) u m m) (smithS p A m m) u m m) u m (ZT.ofNat k) := by
  have l := local_smith_unimodular_left p A m m hp a
  have r := local_smith_unimodular_right p A m m hp a
  refine of_equal hp ?_ (integral_right hp h r.andE₁)
  ipra_mat_mul [local_smith_factorization p A m m hp a,l.andE₂.andE₂.andE₂]

theorem image_bound (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (h : Γ ⊢[PRAAx] bound p (matMul X A u m m) u m (ZT.ofNat (N+k))) :
    let b := cut p A m N
    Γ ⊢[PRAAx] bound p (matMul X (subMat (smithLinv p A m m) zero zero m b) u m b)
      u b (ZT.ofNat k) := by
  have dim : Γ ⊢[PRAAx] le (zero + cut p A m N) m := le_congr (zero_add _).eqSymm (.eqRefl m) (cut_le p A m N)
  exact of_equal hp (matMul_subMat_cols _ _ _ _ _ _ _ dim)
    (leading_columns hp a (transformed_product hp a h))

theorem quotient_bound (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (fit : Γ ⊢[PRAAx] le (cut p A m N + r) m) :
    Γ ⊢[PRAAx] bound p (matMul (subMat (smithL p A m m) (cut p A m N) zero r m) A r m m)
      r m (ZT.ofNat N) := by
  let L := smithL p A m m
  let R := smithR p A m m
  let b := cut p A m N
  have f := local_smith_factorization p A m m hp a
  have q := matEq_subMat fit (Order.le_of_eq (zero_add m)) f
  refine of_equal hp (matMul_subMat_rows L A b r m m m fit) ?_
  refine recover_right hp (local_smith_unimodular_right p A m m hp a) ?_
  exact of_equal hp (matEq_trans (matMul_subMat_rows _ R b r m m m fit) (matEq_symm q))
    (trailing_rows hp a fit)

theorem cut_positive (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (seen : Γ ⊢[PRAAx] neg (bound p A m m (ZT.ofNat N))) :
    Γ ⊢[PRAAx] le one (cut p A m N) := by
  refine OrderTactics.one_le_of_ne_zero ?_
  ipra_enter [e] with [hp,a,seen]
  refine seen.impE (recover_left hp (local_smith_unimodular_left p A m m hp a)
    (recover_right hp (local_smith_unimodular_right p A m m hp a)
      (of_equal hp (matEq_symm (local_smith_factorization p A m m hp a)) ?_)))
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a,e] using [subst_prime,subst_integralRect,subst_cut,
    subst_smithS,subst_atLeast,subst_cell]
  exact tail_entry hp a hi hj (le_congr e.eqSymm (.eqRefl _) (zero_le _))

theorem cut_lt (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (h : Γ ⊢[PRAAx] bound p (matMul X A u m m) u m (ZT.ofNat (N+k)))
    (seen : Γ ⊢[PRAAx] neg (bound p X u m (ZT.ofNat k))) :
    Γ ⊢[PRAAx] lt (cut p A m N) m := by
  ipra_rcases lt_or_le (cut p A m N) m as small | full with [hp,a,h,seen]
  · exact small
  have l := local_smith_unimodular_left p A m m hp a
  have d := isDiagMat_smithS _ _ _ hp a
  have g := transformed_product hp a h
  refine .botE _ (seen.impE (recover_right hp (unimodular_symm _ _ _ _ l) ?_))
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,d,g,full] using [subst_prime,subst_cut,subst_isDiagMat,subst_bound,
    subst_atLeast,subst_cell,subst_matMul,subst_smithS,subst_smithLinv]
  exact visible_entry hp d g hi hj (before (lt_of_lt_of_le hj full))

#print axioms transformed_product
#print axioms image_bound
#print axioms quotient_bound
#print axioms cut_positive
#print axioms cut_lt

end LeanProofs.IPRA.Analysis.RationalSmithCut
