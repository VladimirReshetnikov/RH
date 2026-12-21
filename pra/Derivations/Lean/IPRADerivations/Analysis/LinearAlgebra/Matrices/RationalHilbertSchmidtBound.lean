import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Cauchy–Schwarz for the rectangular Hilbert–Schmidt pairing

The pairing is bilinear and symmetric in the two rectangular matrices.
Write a and b for the squared norms and p for the pairing. Evaluate the
squared norm of −p A + t B at t = a to get a (ab − p²). If neither
squared norm is positive, taking t = 1 instead gives −2p².
This argument requires no division by a potentially zero norm. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open LeanProofs.IPRA (one two)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (add_congr add_commutative multiply_congr multiply_commutative multiply_negative)
open RationalArgmin (rationalLE rationalEq rationalLE_congr)
open RationalArithmetic (add multiply negative recode)
open RationalBlockTriangular (matAdd)
open RationalDivision (subtract positive subtract_self multiply_zero_right multiply_zero_left
  multiply_one_left multiply_recode_right add_zero_left add_zero_right
  multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_recode rationalEq_trans)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixTraceAndProjectors
  (matSub matMul_sub_right matTrace_sub matTrace_congr_matEq matTrace_add matTrace_scale matTrace_mul_cyclic matTrace_transpose)
open RationalMatrixTranspose (transpose_matMul)
open RationalOrderLaws (cancel_positive_rationalLE rationalLE_of_rationalEq_right)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalRepresentationOrder (positive_natCode_of_pos nonneg_num_of_rationalLE_zero rationalEq_zero_of_num_eq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem hsInner_add_left (G₁ G₂ A₁ A₂ B M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ (matAdd A₁ A₂ M N) B M N ≐
      add (hsInner G₁ G₂ A₁ B M N) (hsInner G₁ G₂ A₂ B M N) := by
  unfold hsInner rectMetricAdjoint
  refine (matTrace_congr_matEq ?_).eqTrans (matTrace_add _ _ N)
  ipra_mat_expr

theorem hsInner_add_right (G₁ G₂ A B₁ B₂ M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ A (matAdd B₁ B₂ M N) M N ≐
      add (hsInner G₁ G₂ A B₁ M N) (hsInner G₁ G₂ A B₂ M N) := by
  have h1 : Γ ⊢[PRAAx] _ := matTrace_congr_matEq
    (matMul_add_right (rectMetricAdjoint G₁ G₂ A M N) B₁ B₂ N M N)
  exact h1.eqTrans (matTrace_add _ _ N)

theorem hsInner_sub_left (G H X Y Z m s : PTm n) :
    Γ ⊢[PRAAx] hsInner G H (matSub X Y m s) Z m s ≐
      subtract (hsInner G H X Z m s) (hsInner G H Y Z m s) := by
  unfold hsInner rectMetricAdjoint
  refine (matTrace_congr_matEq ?_).eqTrans (matTrace_sub _ _ s)
  ipra_mat_expr

theorem hsInner_sub_right (G H Z X Y m s : PTm n) :
    Γ ⊢[PRAAx] hsInner G H Z (matSub X Y m s) m s ≐
      subtract (hsInner G H Z X m s) (hsInner G H Z Y m s) :=
  (matTrace_congr_matEq (matMul_sub_right (rectMetricAdjoint G H Z m s) X Y s m s)).eqTrans
    (matTrace_sub _ _ s)

theorem hsInner_scale_left (G₁ G₂ s A B M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ (scaleMat s A M N) B M N ≐
      multiply s (hsInner G₁ G₂ A B M N) := by
  unfold hsInner rectMetricAdjoint
  refine (matTrace_congr_matEq ?_).eqTrans (matTrace_scale s _ N)
  ipra_mat_expr

theorem hsInner_scale_right (G₁ G₂ s A B M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ A (scaleMat s B M N) M N ≐
      multiply s (hsInner G₁ G₂ A B M N) := by
  have h1 : Γ ⊢[PRAAx] _ := matTrace_congr_matEq
    (scaleMat_mul_left s (rectMetricAdjoint G₁ G₂ A M N) B N M N)
  exact h1.eqTrans (matTrace_scale s _ N)

theorem hsInner_symm (G₁ G₂ A B M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ A B M N ≐ hsInner G₁ G₂ B A M N := by
  have pair := rectMetricAdjoint_pair G₁ G₂ A M N hG₂nz
  have flip := adjoint_pair_flip hG₁sym hG₂sym pair
  let U := rectMetricAdjoint G₁ G₂ A M N
  let C := matMul (matMul (transpose B M N) G₁ N M M) A N M N
  have hT : Γ ⊢[PRAAx] matEq (transpose (matMul U B N M N) N N)
      (matMul C (ratInv G₂ N) N N N) N N := by
    dsimp only [C, U]
    ipra_mat_mul [transpose_matMul (rectMetricAdjoint G₁ G₂ A M N) B N M N,
      flip, ratInv_mul_right G₂ N hG₂nz]
  have hR : Γ ⊢[PRAAx] matEq (matMul (ratInv G₂ N) C N N N)
      (matMul (rectMetricAdjoint G₁ G₂ B M N) A N M N) N N := by
    dsimp only [C, rectMetricAdjoint]
    ipra_mat_mul
  exact (matTrace_transpose _ N).eqSymm.eqTrans ((matTrace_congr_matEq hT).eqTrans
    ((matTrace_mul_cyclic C (ratInv G₂ N) N N).eqTrans (matTrace_congr_matEq hR)))

private theorem scalar_two_positive : Γ ⊢[PRAAx] positive (natCode (two : PTm n)) :=
  positive_natCode_of_pos (le_succ_self one)

theorem add_self_eq_mul_two (a : PTm n) :
    Γ ⊢[PRAAx] add a a ≐ multiply (natCode (two : PTm n)) a := by
  have e := RationalDivision.rationalEq_multiply_one_left (Γ := Γ) a
  exact ((multiply_congr (GaussianRationalSyntheticBounds.natCode_congr (succ_eq_add_one one)) (.eqRefl a)).eqTrans
    ((RationalNaturalProducts.multiply_split_nat a one one).eqTrans
      (RationalDivision.add_rationalEq_congr e e))).eqSymm

export RationalOrderLaws (le_right_of_zero_le_sub_left)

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
  apply (RationalOrderLaws.rationalLE_iff_zero_le_subtract _ _).iffMpr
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
