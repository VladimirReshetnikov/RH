import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadAdjoint

/-! # Jacobi coordinates and Gaussian Gram matrix entries

Use the convention that ⟨u,v⟩ conjugates the first argument.
Consequently TT* at (r,t) reads the pairing of rows t and r. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint gram)
open GaussianMatrixEnergy (column entry_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_dot_zero scalar_dot_succ)
open GaussianRationalMetric (qnormSq squaredTolerance)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (add)
open RationalDivision (rationalEq_of_eq add_rationalEq_congr)
open RationalGaussianEmbedding (embed_zero scalar_recode_zero scalarZero subst_scalarZero)
open RationalGaussianRealPart (real_zero rational_sum_zero)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k r t Q i j N : PTm n}

theorem product_parts (u v : PTm n) :
    Γ ⊢[PRAAx] rationalEq (fstT (qmul (point u) v)) (realPair u v) ⋏
      rationalEq (sndT (qmul (point u) v)) (imagPair u v) := by
  have iz := (congrSnd (embed_zero (Γ := Γ) (n := n))).eqSymm.eqTrans (snd_pair _ _)
  refine .andI (derive ?_) (derive ?_)
  all_goals
    ipra_scalar_norm [qmul,point,qadd,GaussianRationalPhaseCertificate.conjugatePoint,
      exactEq (fst_pair (Γ := Γ) _ _),exactEq (snd_pair (Γ := Γ) _ _),
      exactEq (real_zero (Γ := Γ)),exactEq iz,realPair,imagPair]
    ring

theorem pairing_zero (T i j : PTm n) :
    Γ ⊢[PRAAx] qzero ≐ pairing T zero i j :=
  embed_zero.eqSymm.eqTrans (congrPairT (scalar_recode_zero.eqTrans (cross_zero T i j).eqSymm)
    (rational_sum_zero _ _).eqSymm)

theorem pairing_succ (T m i j : PTm n) :
    Γ ⊢[PRAAx] qadd (pairing T m i j) (qmul (point (cell T m i)) (cell T m j)) ≐
      pairing T (succ m) i j := by
  have p := product_parts (Γ := Γ) (cell T m i) (cell T m j)
  refine congrPairT ?_ ?_
  · exact (add_rationalEq_congr (rationalEq_of_eq (fst_pair _ _)) p.andE₁).eqTrans (cross_succ _ _ _ _).eqSymm
  · refine (add_rationalEq_congr (rationalEq_of_eq (snd_pair _ _)) p.andE₂).eqTrans ?_
    exact ((RationalFiniteSum.sum_succ _ _ _).eqTrans
      (add_congr (.eqRefl _) (imag_at _ _ _ _))).eqSymm

theorem gram_pairing_prefix (T j : PTm n) (hN : Γ ⊢[PRAAx] le N m) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] scalarDot (adjoint T m k) T N i j ≐ pairing T N i j := by
  ipra_induct_upto N using [subst_scalarDot,subst_pairing,subst_adjoint]
  · exact (scalar_dot_zero _ _ _ _).eqTrans (pairing_zero _ _ _)
  · ipra_step [ih,hx] with [hi,hN] using [subst_scalarDot,subst_pairing,subst_adjoint]
    refine (scalar_dot_succ _ _ _ _ _).eqTrans ?_
    exact (qadd_congr ih (qmul_congr (adjoint_at _ _ _ _ _ (lt_of_lt_of_le hx hN) hi) (.eqRefl _))).eqTrans (pairing_succ _ _ _ _)

theorem gram_pairing (T m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (gram T m k) i j ≐ pairing T m i j :=
  (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (gram_pairing_prefix T j (le_refl m) hi)

theorem cross_self (T m i : PTm n) : Γ ⊢[PRAAx] cross T m i i ≐ column T m i := by
  apply RationalFiniteSum.sum_ext
  unfold RationalFiniteSum.termwiseEq
  ipra_enter [_hr] using [RationalArgmin.subst_rationalEq,RationalFiniteSum.subst_term]
  exact rationalEq_of_eq ((cross_at _ _ _ _).eqTrans (entry_at _ _ _).eqSymm)

theorem imag_self (T m i : PTm n) : Γ ⊢[PRAAx] imagCross T m i i ≐ scalarZero := by
  ipra_induct m using [subst_imagCross,subst_scalarZero]
  · exact rational_sum_zero _ _
  · ipra_step [ih] using [subst_imagCross,subst_scalarZero]
    refine (RationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    refine (add_congr ih (imag_at _ _ _ _)).eqTrans ?_
    refine (add_congr (.eqRefl _) ?_).eqTrans
      ((RationalDivision.add_zero_left _).eqTrans scalar_recode_zero)
    exact (RationalDivision.subtract_congr (.eqRefl _)
      (RationalAlgebra.multiply_commutative _ _)).eqTrans (RationalDivision.subtract_self _)

theorem gram_diagonal (T m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] cell (gram T m k) i i ≐ pairT (column T m i) scalarZero :=
  (gram_pairing T m hi hi).eqTrans (congrPairT (cross_self _ _ _) (imag_self _ _ _))

theorem row_gram_pairing_prefix (T : PTm n) (hN : Γ ⊢[PRAAx] le N k) (hr : Γ ⊢[PRAAx] lt r m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] scalarDot T (adjoint T m k) N r t ≐ pairing (transpose T m k) N t r := by
  ipra_induct_upto N using [subst_scalarDot,subst_pairing,subst_adjoint,subst_transpose]
  · exact (scalar_dot_zero _ _ _ _).eqTrans (pairing_zero _ _ _)
  · ipra_step [ih,hx] with [hr,ht,hN] using [subst_scalarDot,subst_pairing,subst_adjoint,subst_transpose]
    have hx := lt_of_lt_of_le hx hN
    refine (scalar_dot_succ _ _ _ _ _).eqTrans ?_
    refine (qadd_congr ih ?_).eqTrans (pairing_succ _ _ _ _)
    refine (qmul_commutative _ _).eqTrans (qmul_congr ?_ (transpose_lookup _ _ _ _ _ hx hr).eqSymm)
    exact (adjoint_at _ _ _ _ _ ht hx).eqTrans
      (GaussianRationalConjugation.point_congr (transpose_lookup _ _ _ _ _ hx ht).eqSymm)

theorem row_gram_pairing (T k : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] cell (rightMap T (adjoint T m k) m k m) r t ≐ pairing (transpose T m k) k t r :=
  (right_map_cell _ _ _ _ _ _ _ hr ht).eqTrans (row_gram_pairing_prefix T (le_refl k) hr ht)

theorem representative_gram (T m : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let U := representative T m k Q
    Γ ⊢[PRAAx] rationalLE (qnormSq (cell (gram U m k) i j)) (RationalJacobi.twice (squaredTolerance one Q)) :=
  rationalLE_congr (qnormSq_congr (gram_pairing _ _ hi hj).eqSymm) (.eqRefl _)
    (nearDiagonal_at (representative_spec T m k hq).andE₂.andE₁ hi hj hne)

theorem representative_row_gram (T k : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (hr : Γ ⊢[PRAAx] lt r m) (ht : Γ ⊢[PRAAx] lt t m) :
    let U := representative T m k Q
    Γ ⊢[PRAAx] cell (rightMap U (adjoint U m k) m k m) r t ≐
      cell (rightMap T (adjoint T m k) m k m) r t :=
  ipra_chain [row_gram_pairing _ _ hr ht,representative_pairing T k hq ht hr,(row_gram_pairing _ _ hr ht).eqSymm]

#print axioms product_parts
#print axioms pairing_zero
#print axioms pairing_succ
#print axioms gram_pairing_prefix
#print axioms gram_pairing
#print axioms cross_self
#print axioms imag_self
#print axioms gram_diagonal
#print axioms row_gram_pairing_prefix
#print axioms row_gram_pairing
#print axioms representative_gram
#print axioms representative_row_gram

end LeanProofs.IPRA.Analysis.GaussianJacobi
