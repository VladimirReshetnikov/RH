import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnReplacement

/-! # Linearity in one column of a Gaussian rational determinant

We replace a complete column by the corresponding column of another
table. The replacement also works for polynomial cells. The scalar
proof splits each signed word product at the replaced position. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianColumnLinearity

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalFiniteProduct (qprod product_succ product_split product_index_congr
  product_congr_bounded offset_at)
open GaussianRationalHorner (qmul qadd subst_qadd subst_qmul)
open GaussianRationalPolynomialBuffers (distribute_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarDeterminant (scalarDet scalar_leibniz scalarSum signedTerm signed_body_at
  rawProduct factorData factorBody subst_factorData factor_body_at)
open RationalArithmetic (select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D z m s i j : PTm n}

private def body : PTm 3 :=
  let d := var 2
  select (eqb (var 1) (sndT (sndT d)))
    (cell (fstT d) (var 0) (var 1)) (cell (fstT (sndT d)) (var 0) (var 1))

def insertColumn (A B m s : PTm n) := table body m m (pairT A (pairT B s))
ipra_subst insertColumn

theorem lookup (A B s : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (insertColumn A B m s) i j ≐ select (eqb j s) (cell A i j) (cell B i j) := by
  refine (table_lookup body _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [body]

theorem selected (A B : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] cell (insertColumn A B m s) i s ≐ cell B i s :=
  (lookup A B s hi hs).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

theorem unchanged (A B : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (j ≐ s)) :
    Γ ⊢[PRAAx] cell (insertColumn A B m s) i j ≐ cell A i j :=
  (lookup A B s hi hj).eqTrans (select_zero _ _ _ (eqb_of_ne hne))

def wordPrefix (A m w j : PTm n) := qprod factorBody j (factorData A m w)
ipra_subst wordPrefix

theorem prefix_step (A m w j : PTm n) :
    Γ ⊢[PRAAx] wordPrefix A m w (succ j) ≐ qmul (wordPrefix A m w j) (cell A (digit m w j) j) :=
  (product_succ _ _ _).eqTrans (qmul_congr (.eqRefl _) (factor_body_at A m w j))

theorem prefix_before (A B w : PTm n) (hs : Γ ⊢[PRAAx] le s m) :
    Γ ⊢[PRAAx] wordPrefix (insertColumn A B m s) m w s ≐ wordPrefix A m w s := by
  apply product_congr_bounded
  ipra_enter [hi] with [hs] using [subst_factorData,subst_insertColumn]
  ipra_scope r sh Δ shifting [A,B,m,s,w]
  have hr := le_trans hi hs
  exact (factor_body_at _ _ _ _).eqTrans ((unchanged A' B' (digit_bound _ _ _ hr) hr
    (Common.ne_of_lt hi)).eqTrans (factor_body_at _ _ _ _).eqSymm)

def tail (A m w s : PTm n) :=
  qprod (offB factorBody) (monus m (succ s)) (pairT (succ s) (factorData A m w))

private theorem tail_after (A B w : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] tail (insertColumn A B m s) m w s ≐ tail A m w s := by
  apply product_congr_bounded
  ipra_enter [hi] with [hs] using [subst_pairT,subst_factorData,subst_insertColumn]
  ipra_scope r sh Δ shifting [A,B,m,s,w]
  have hr : Δ ⊢[PRAAx] lt (succ s'+r) m' :=
    le_congr (add_succ _ _) (eq_add_of_le hs).eqSymm (Common.add_le_add (le_refl _) hi)
  have ne : Δ ⊢[PRAAx] neg (succ s'+r ≐ s') :=
    .impI ((Common.ne_of_lt (le_add_right (succ s') r)).wk.impE Prf.hyp0.eqSymm)
  refine (offset_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (offset_at _ _ _ _).eqSymm)
  exact (factor_body_at _ _ _ _).eqTrans ((unchanged A' B' (digit_bound _ _ _ hr) hr ne).eqTrans
    (factor_body_at _ _ _ _).eqSymm)

theorem word_split (A B w : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] rawProduct (insertColumn A B m s) m w ≐
      qmul (qmul (wordPrefix A m w s) (cell B (digit m w s) s)) (tail A m w s) := by
  refine (product_index_congr _ (eq_add_of_le hs) (.eqRefl _)).eqTrans
    ((product_split _ _ _ _).eqTrans (qmul_congr ?_ (tail_after A B w hs)))
  exact (prefix_step _ _ _ _).eqTrans (qmul_congr (prefix_before A B w (le_of_lt hs))
    (selected A B (digit_bound _ _ _ hs) hs))

def relation (B C D z m s : PTm n) :=
  let read (X : PTm n) := cell (Syn.shift X) (var 0) (Syn.shift s)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ qmul (Syn.shift z) (read B) ≐ qadd (read C) (read D))

ipra_subst relation [Syn.shift_subst,Syn.subst_shift,subst_qadd,subst_qmul,subst_cell]

theorem relation_at (h : Γ ⊢[PRAAx] relation B C D z m s) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] qmul z (cell B i s) ≐ qadd (cell C i s) (cell D i s) := by
  ipra_elim h at i with [hi] using [subst_qmul,subst_qadd,subst_cell]

private theorem times_left {a b c : PTm n} (r : PTm n)
    (h : Γ ⊢[PRAAx] qmul z a ≐ qadd b c) :
    Γ ⊢[PRAAx] qmul z (qmul r a) ≐ qadd (qmul r b) (qmul r c) :=
  (qmul_associative z r a).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
      ((qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) h).eqTrans (qmul_add _ _ _))))

private theorem times_right {a b c : PTm n} (r : PTm n)
    (h : Γ ⊢[PRAAx] qmul z a ≐ qadd b c) :
    Γ ⊢[PRAAx] qmul z (qmul a r) ≐ qadd (qmul b r) (qmul c r) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr h (.eqRefl _)).eqTrans (distribute_right _ _ _))

theorem term_linear (A t : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (h : Γ ⊢[PRAAx] relation B C D z m s) :
    Γ ⊢[PRAAx] qmul z (signedTerm (insertColumn A B m s) m t) ≐
      qadd (signedTerm (insertColumn A C m s) m t) (signedTerm (insertColumn A D m s) m t) := by
  refine times_left _ ?_
  let w := GaussianPolynomialDeterminant.wordCode m t
  refine (qmul_congr (.eqRefl z) (word_split A B w hs)).eqTrans (Prf.eqTrans ?_
    (qadd_congr (word_split A C w hs) (word_split A D w hs)).eqSymm)
  exact times_right _ (times_left _ (relation_at h (digit_bound _ _ _ hs)))

theorem determinant_linear (A : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (h : Γ ⊢[PRAAx] relation B C D z m s) :
    Γ ⊢[PRAAx] qmul z (scalarDet (insertColumn A B m s) m) ≐
      qadd (scalarDet (insertColumn A C m s) m) (scalarDet (insertColumn A D m s) m) := by
  refine (qmul_congr (.eqRefl _) (scalar_leibniz _ _)).eqTrans (Prf.eqTrans ?_
    (qadd_congr (scalar_leibniz _ _) (scalar_leibniz _ _)).eqSymm)
  unfold scalarSum
  ipra_qsum_congr [ht] with [hs,h] using [subst_relation,subst_insertColumn]
  ipra_scope t sh Δ shifting [A]
  exact (qmul_congr (.eqRefl _) (signed_body_at _ _ _)).eqTrans
    ((term_linear A' t hs h).eqTrans (qadd_congr (signed_body_at _ _ _) (signed_body_at _ _ _)).eqSymm)

#print axioms lookup
#print axioms prefix_before
#print axioms word_split
#print axioms term_linear
#print axioms determinant_linear

end LeanProofs.IPRA.Analysis.GaussianColumnLinearity
