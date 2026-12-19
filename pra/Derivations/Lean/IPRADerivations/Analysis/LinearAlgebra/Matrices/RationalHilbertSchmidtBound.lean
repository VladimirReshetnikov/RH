import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Cauchy–Schwarz for the rectangular Hilbert–Schmidt pairing

Write a and b for the squared norms and p for the pairing. Evaluate the
squared norm of −p A + t B at t = a to get a (ab − p²). If neither
squared norm is positive, taking t = 1 instead gives −2p².
This argument requires no division by a potentially zero norm. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalBlockTriangular (matAdd)
open RationalLocalInversion (scaleMat)
open RationalGaussianEmbedding (scalarZero scalarOne)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (add multiply negative recode)
open RationalAlgebra (add_congr add_commutative multiply_congr multiply_commutative multiply_negative)
open RationalArgmin (rationalLE rationalEq rationalLE_congr)
open RationalDivision (positive subtract_self multiply_zero_right multiply_zero_left
  multiply_one_left multiply_recode_right add_zero_left add_zero_right
  multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_recode rationalEq_trans)
open RationalPositiveDefiniteInverse (cancel_positive_rationalLE rationalLE_of_rationalEq_right)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero rationalEq_zero_of_num_eq)
open private le_right_of_zero_le_sub_left add_self_eq_mul_two scalar_two_positive from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def testSquare (a b p t : PTm n) :=
  add (multiply (negative p) (add (multiply (negative p) a) (multiply t p)))
    (multiply t (add (multiply (negative p) p) (multiply t b)))

private theorem test_nonneg (G H A B M N t : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N) :
    Γ ⊢[PRAAx] rationalLE scalarZero
      (testSquare (hsNormSq G H A M N) (hsNormSq G H B M N) (hsInner G H A B M N) t) := by
  let p := hsInner G H A B M N
  let C := matAdd (scaleMat (negative p) A M N) (scaleMat t B M N) M N
  have symm := hsInner_symm G H B A M N gs hs (symmetric_positive_nonzero H N hs hp)
  refine rationalLE_congr (.eqRefl _) ?_ (hsNormSq_nonneg G H C M N gs gp hs hp)
  unfold hsNormSq C testSquare
  refine (hsInner_add_left _ _ _ _ _ _ _).eqTrans (add_congr ?_ ?_)
  · refine (hsInner_scale_left _ _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
    exact (hsInner_add_right _ _ _ _ _ _ _).eqTrans
      (add_congr (hsInner_scale_right _ _ _ _ _ _ _) (hsInner_scale_right _ _ _ _ _ _ _))
  · refine (hsInner_scale_left _ _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
    refine (hsInner_add_right _ _ _ _ _ _ _).eqTrans (add_congr ?_ (hsInner_scale_right _ _ _ _ _ _ _))
    exact (hsInner_scale_right _ _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _) symm)

private theorem neg_mul (p a : PTm n) :
    Γ ⊢[PRAAx] multiply (negative p) a ≐ negative (multiply a p) :=
  (multiply_commutative _ _).eqTrans (multiply_negative _ _)

private theorem positive_bound {a b p : PTm n}
    (pos : Γ ⊢[PRAAx] positive a)
    (test : Γ ⊢[PRAAx] rationalLE scalarZero (testSquare a b p a)) :
    Γ ⊢[PRAAx] rationalLE (multiply p p) (multiply a b) := by
  have e : Γ ⊢[PRAAx] add (multiply (negative p) a) (multiply a p) ≐ scalarZero :=
    (add_commutative _ _).eqTrans
      ((add_congr (.eqRefl _) (neg_mul p a)).eqTrans (subtract_self _))
  have eval : Γ ⊢[PRAAx] testSquare a b p a ≐
      recode (multiply a (add (multiply a b) (negative (multiply p p)))) := by
    refine (add_congr ((multiply_congr (.eqRefl _) e).eqTrans (multiply_zero_right _))
      (multiply_congr (.eqRefl _) ?_)).eqTrans (add_zero_left _)
    exact (add_commutative _ _).eqTrans (add_congr (.eqRefl _) (neg_mul p p))
  apply le_right_of_zero_le_sub_left (rationalEq_refl _)
  apply cancel_positive_rationalLE pos
  exact rationalLE_of_rationalEq_right
    (rationalEq_trans (rationalEq_of_eq eval) (rationalEq_recode _))
    (rationalLE_congr (multiply_zero_right a).eqSymm (.eqRefl _) test)

private theorem null_bound {a b p : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) (hb : Γ ⊢[PRAAx] rationalEq b scalarZero)
    (test : Γ ⊢[PRAAx] rationalLE scalarZero (testSquare a b p scalarOne)) :
    Γ ⊢[PRAAx] rationalLE (multiply p p) (multiply a b) := by
  let v := negative (multiply p p)
  have av := (multiply_rationalEq_congr (rationalEq_refl (negative p)) ha).eqTrans
    (multiply_zero_right _)
  have bv := (multiply_rationalEq_congr (rationalEq_refl scalarOne) hb).eqTrans
    (multiply_zero_right _)
  have l : Γ ⊢[PRAAx] multiply (negative p)
      (add (multiply (negative p) a) (multiply scalarOne p)) ≐ v := by
    have e := (add_congr av (.eqRefl (multiply scalarOne p))).eqTrans (add_zero_left _)
    exact (multiply_congr (.eqRefl _) e).eqTrans ((multiply_recode_right _ _).eqTrans
      ((multiply_congr (.eqRefl _) (multiply_one_left p)).eqTrans
        ((multiply_recode_right _ _).eqTrans (neg_mul p p))))
  have r : Γ ⊢[PRAAx] multiply scalarOne
      (add (multiply (negative p) p) (multiply scalarOne b)) ≐ recode v := by
    have e := (add_congr (neg_mul p p) bv).eqTrans (add_zero_right _)
    exact (multiply_congr (.eqRefl _) e).eqTrans
      ((multiply_recode_right _ _).eqTrans (multiply_one_left v))
  have eval : Γ ⊢[PRAAx] testSquare a b p scalarOne ≐ multiply (natCode two) v :=
    (add_congr l r).eqTrans ((RationalDivision.add_recode_right _ _).eqTrans (add_self_eq_mul_two _))
  have hv := cancel_positive_rationalLE scalar_two_positive
    (rationalLE_congr (multiply_zero_right _).eqSymm eval test)
  have prod := (multiply_rationalEq_congr ha hb).eqTrans (multiply_zero_left _)
  refine le_right_of_zero_le_sub_left ?_ hv
  exact rationalEq_symm (rationalEq_trans (rationalEq_of_eq
    ((add_congr prod (.eqRefl v)).eqTrans (add_zero_left v))) (rationalEq_recode v))

theorem hs_cauchy_schwarz (G H A B M N : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N) :
    Γ ⊢[PRAAx] rationalLE (multiply (hsInner G H A B M N) (hsInner G H A B M N))
      (multiply (hsNormSq G H A M N) (hsNormSq G H B M N)) := by
  let a := hsNormSq G H A M N
  let b := hsNormSq G H B M N
  have na := nonneg_num_of_rationalLE_zero (hsNormSq_nonneg G H A M N gs gp hs hp)
  have nb := nonneg_num_of_rationalLE_zero (hsNormSq_nonneg G H B M N gs gp hs hp)
  have symm := hsInner_symm G H B A M N gs hs (symmetric_positive_nonzero H N hs hp)
  refine .orE (lt_or_eq_of_le na) ?_ (.orE (lt_or_eq_of_le nb).wk ?_ ?_)
  · exact positive_bound .hyp0 (test_nonneg G H A B M N a gs gp hs hp).wk
  · exact rationalLE_congr (multiply_congr symm symm).wk.wk (multiply_commutative b a)
      (positive_bound .hyp0 (test_nonneg G H B A M N b gs gp hs hp).wk.wk)
  · exact null_bound (rationalEq_zero_of_num_eq .hyp1) (rationalEq_zero_of_num_eq .hyp0)
      (test_nonneg G H A B M N scalarOne gs gp hs hp).wk.wk

#print axioms hs_cauchy_schwarz

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
