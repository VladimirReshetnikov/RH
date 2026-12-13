import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedTowerHenselSeed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramChange
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank

/-!
# Coded Split Neighbor Determinants & Tower Packages

Determinant, scalar-norm, and scaled-isometry laws for split neighbors and
cyclotomic tower lattices in the coded GRH completion framework.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedSplitNeighborDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalConjugation (point point_congr point_canonical point_one)
open GaussianRationalFiniteProduct (qprod offset_at product_congr_bounded product_index_congr product_split)
open GaussianRationalFiniteRoots (canonical_zero_of_represented_norm_zero)
open GaussianRationalHorner (qzero qmul canonical canonical_congr qmul_canonical ofGaussian)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalNaturalScale (naturalPoint natural_point_one natural_point_mul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalProductAlgebra
  (oneTerms product_one_of_terms multiplyBody multiply_body_at product_multiply)
open GaussianRationalReciprocal (normNumerator reciprocal reciprocal_identity)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qmul_congr)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianScalarDeterminant
  (scalarDet scalar_det_canonical scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarTriangularDeterminant
  (belowZeros belowRow subst_belowRow diagonalBody diagonalProduct diagonal_body_at upper_triangular_det)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open SpreadCodedCyclotomicGramInverse
  (towerLattice towerAlpha towerBeta iterWidth ordinary_tower_discriminant_coprime_of_room)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedKroneckerDeterminant (detPos detNeg detDisc)
open SpreadCodedLatticeGeometry
  (diagSplit diagSplit_at subst_diagSplit splitDiagEntry_eq splitDiagEntry_ne
   splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail splitNeighborForm coded_split_neighbor)
open SpreadCodedMatrixAlgebra
  (matScale matSub matId matScale_congr matScale_mul matScale_one matId_canonical
   canonicalCells same_refl adjoint_id rightMap_id_left rightMap_id_right rightMap_scale_right
   canonical_of_self_adjoint)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible)
open SpreadCodedTowerHenselSeed
  (rightMap_same_matrixProduct qmul_naturalPoint_ofGaussian_oneCode self_adjoint_congr_dim
   general_lattice_inverse_pair towerLatticeInv henselLiftOfApprox
   tower_conductor_hensel_at_precision_of_room)
open SpreadMatrixTrace (same read chain flip pre post subst_same)
open SpreadNeighborOrdinaryConductor
  (bases exponents bases_guard conductor tower_conductor degree_totient subst_conductor)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadNeighborTraceForm (pull compose)
open SpreadOrthogonalProjector (adjoint)
open TerminalRowGramChange (adjoint_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

section ScalarDeterminantHelpers

theorem normNumerator_pos_of_ne_zero (q : PTm n)
    (hq : Γ ⊢[PRAAx] canonical q)
    (hne : Γ ⊢[PRAAx] neg (q ≐ qzero)) :
    Γ ⊢[PRAAx] le one (normNumerator q) := by
  let k := normNumerator q
  refine .orE (zero_or_succ k) ?_ ?_
  · exact .botE _ (.impE hne.wk
      (canonical_zero_of_represented_norm_zero q (rawGaussian q) (rawDen q)
        hq.wk (raw_den_positive q) (raw_represents q) Prf.hyp0))
  · exact le_of_eq_add (d := pred k) (Prf.hyp0.eqTrans (by ipra_ring))

theorem qmul_cancel_left (a x y : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hy : Γ ⊢[PRAAx] canonical y)
    (hne : Γ ⊢[PRAAx] neg (a ≐ qzero))
    (heq : Γ ⊢[PRAAx] qmul a x ≐ qmul a y) :
    Γ ⊢[PRAAx] x ≐ y := by
  have hN := normNumerator_pos_of_ne_zero a ha hne
  have hinv : Γ ⊢[PRAAx] qmul (reciprocal a) a ≐ GaussianRationalReciprocal.qone :=
    (qmul_commutative (reciprocal a) a).eqTrans (reciprocal_identity a hN)
  have hx_back : Γ ⊢[PRAAx] qmul (reciprocal a) (qmul a x) ≐ x :=
    (qmul_associative (reciprocal a) a x).eqSymm.eqTrans
      ((qmul_congr hinv (.eqRefl x)).eqTrans
        ((qmul_commutative _ x).eqTrans (qmul_one_right x hx)))
  have hy_back : Γ ⊢[PRAAx] qmul (reciprocal a) (qmul a y) ≐ y :=
    (qmul_associative (reciprocal a) a y).eqSymm.eqTrans
      ((qmul_congr hinv (.eqRefl y)).eqTrans
        ((qmul_commutative _ y).eqTrans (qmul_one_right y hy)))
  exact hx_back.eqSymm.eqTrans ((qmul_congr (.eqRefl (reciprocal a)) heq).eqTrans hy_back)

theorem qmul_eq_one_of_mul_self (a x : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hne : Γ ⊢[PRAAx] neg (a ≐ qzero))
    (hself : Γ ⊢[PRAAx] qmul a x ≐ a) :
    Γ ⊢[PRAAx] x ≐ qone :=
  qmul_cancel_left a x qone ha hx qone_canonical hne
    (hself.eqTrans (qmul_one_right a ha).eqSymm)

theorem scalarDet_canonical (A m : PTm n) :
    Γ ⊢[PRAAx] canonical (scalarDet A m) :=
  scalar_det_canonical A m

theorem scalarCellsEqual_of_same (A B m : PTm n)
    (h : Γ ⊢[PRAAx] same A B m m) :
    Γ ⊢[PRAAx] scalarCellsEqual A B m := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi, hj] with [h] using [subst_same]
  exact value_equal_of_code (read h hi hj)

theorem scalarDet_of_same (A B m : PTm n)
    (h : Γ ⊢[PRAAx] same A B m m) :
    Γ ⊢[PRAAx] scalarDet A m ≐ scalarDet B m :=
  scalar_det_congr A B m (scalarCellsEqual_of_same A B m h)

theorem detDisc_of_scalarDet_eq (A B m : PTm n)
    (h : Γ ⊢[PRAAx] scalarDet A m ≐ scalarDet B m) :
    Γ ⊢[PRAAx] detDisc A m ≐ detDisc B m := by
  unfold detDisc detPos detNeg
  ipra_congr (monus (RationalSupMetric.numeratorOf (fstT (var 0))).pos
    (RationalSupMetric.numeratorOf (fstT (var 0))).neg : PTm 1) with [h]
    using [RationalSupMetric.numeratorOf, PTm.subst_monus, subst_fstT]

theorem scalarDet_rightMap (A B m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (rightMap A B m m m) m ≐ qmul (scalarDet A m) (scalarDet B m) :=
  (scalarDet_of_same _ _ m (rightMap_same_matrixProduct A B m)).eqTrans (scalar_det_multiply A B m)

theorem scalarDet_pull (T X N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (pull T X N) N ≐
      qmul (point (scalarDet X N)) (qmul (scalarDet T N) (scalarDet X N)) := by
  unfold pull
  exact (scalarDet_rightMap (adjoint X N N) (GaussianRationalRightMapRank.rightMap T X N N N) N).eqTrans
    (qmul_congr (adjoint_determinant X N) (scalarDet_rightMap T X N))

end ScalarDeterminantHelpers

section CodedIsometryGroupoid

theorem coded_isometry_refl (T N : PTm n)
    (hT : Γ ⊢[PRAAx] canonicalCells T N N) :
    Γ ⊢[PRAAx] same (pull T (matId N) N) T N N := by
  unfold pull
  have hR := rightMap_id_right (Γ := Γ) T N N hT
  have hA := adjoint_id (Γ := Γ) N
  exact chain (post _ N hA) (chain (pre (matId N) N hR) (rightMap_id_left T N N hT))

theorem coded_isometry_trans (T T1 T2 X Y N : PTm n)
    (h1 : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (h2 : Γ ⊢[PRAAx] same (pull T1 Y N) T2 N N) :
    Γ ⊢[PRAAx] same (pull T (GaussianRationalRightMapRank.rightMap X Y N N N) N) T2 N N :=
  chain (compose T X Y N) (chain (pull_congr h1 (same_refl Y N N)) h2)

theorem coded_isometry_symm (T T1 X Y N : PTm n)
    (hT : Γ ⊢[PRAAx] canonicalCells T N N)
    (h1 : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (hinv : Γ ⊢[PRAAx] same (GaussianRationalRightMapRank.rightMap X Y N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (pull T1 Y N) T N N :=
  chain (flip (pull_congr h1 (same_refl Y N N)))
    (chain (flip (compose T X Y N))
      (chain (pull_congr (same_refl T N N) hinv) (coded_isometry_refl T N hT)))

theorem coded_isometry_symm_of_scaled_inv (T T1 X Y d N : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hT : Γ ⊢[PRAAx] canonicalCells T N N)
    (h1 : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (hinv : Γ ⊢[PRAAx] same (GaussianRationalRightMapRank.rightMap X Y N N N)
      (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (pull T1 (matScale (ofGaussian ComplexLogarithmRemainder.oneCode d) Y N N) N) T N N := by
  let invD := ofGaussian ComplexLogarithmRemainder.oneCode d
  have hXY : Γ ⊢[PRAAx] same
      (GaussianRationalRightMapRank.rightMap X (matScale invD Y N N) N N N) (matId N) N N := by
    have p1 := rightMap_scale_right (Γ := Γ) invD X Y N N N
    have p2 := matScale_congr (.eqRefl invD) hinv
    have p3 := matScale_mul (Γ := Γ) invD (naturalPoint d) (matId N) N N
    have hMul : Γ ⊢[PRAAx] qmul invD (naturalPoint d) ≐ qone :=
      (qmul_commutative invD (naturalPoint d)).eqTrans (qmul_naturalPoint_ofGaussian_oneCode hd)
    have p4 := matScale_congr hMul (same_refl (matId N) N N)
    have p5 := matScale_one (Γ := Γ) (matId N) N N (matId_canonical N)
    exact chain p1 (chain p2 (chain p3 (chain p4 p5)))
  exact coded_isometry_symm T T1 X (matScale invD Y N N) N hT h1 hXY

theorem coded_isometry_det (T T1 X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T1 N N) :
    Γ ⊢[PRAAx] scalarDet T1 N ≐
      qmul (point (scalarDet X N)) (qmul (scalarDet T N) (scalarDet X N)) :=
  (scalarDet_of_same _ _ N h).eqSymm.eqTrans (scalarDet_pull T X N)

theorem coded_isometry_det_eq_of_unit_norm (T T1 X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (hun : Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone) :
    Γ ⊢[PRAAx] scalarDet T1 N ≐ scalarDet T N :=
  (coded_isometry_det T T1 X N h).eqTrans
    ((commute_nested (point (scalarDet X N)) (scalarDet T N) (scalarDet X N)).eqTrans
      ((qmul_congr (.eqRefl (scalarDet T N)) hun).eqTrans
        (qmul_one_right (scalarDet T N) (scalarDet_canonical T N))))

theorem coded_isometry_detDisc_eq_of_unit_norm (T T1 X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (hun : Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone) :
    Γ ⊢[PRAAx] detDisc T1 N ≐ detDisc T N :=
  detDisc_of_scalarDet_eq T1 T N (coded_isometry_det_eq_of_unit_norm T T1 X N h hun)

theorem coded_automorphism_det_norm_one (T X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T N N)
    (hne : Γ ⊢[PRAAx] neg (scalarDet T N ≐ qzero)) :
    Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone := by
  have heq : Γ ⊢[PRAAx] qmul (scalarDet T N) (qmul (point (scalarDet X N)) (scalarDet X N)) ≐ scalarDet T N :=
    (commute_nested (point (scalarDet X N)) (scalarDet T N) (scalarDet X N)).eqSymm.eqTrans
      (coded_isometry_det T T X N h).eqSymm
  exact qmul_eq_one_of_mul_self (scalarDet T N) (qmul (point (scalarDet X N)) (scalarDet X N))
    (scalarDet_canonical T N) (qmul_canonical _ _) hne heq

theorem coded_automorphism_det_norm_one_of_rank (T X N : PTm n)
    (h : Γ ⊢[PRAAx] same (pull T X N) T N N)
    (hshape : Γ ⊢[PRAAx] shape T N N)
    (hrank : Γ ⊢[PRAAx] rank T N N ≐ N) :
    Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone :=
  coded_automorphism_det_norm_one T X N h (scalar_det_nonzero_of_rank T N hshape hrank)

end CodedIsometryGroupoid

section SplitNeighborDeterminant

private theorem lt_add_of_lt_monus {m i N : PTm n}
    (hm : Γ ⊢[PRAAx] le m N) (hi : Γ ⊢[PRAAx] lt i (monus N m)) :
    Γ ⊢[PRAAx] lt (m + i) N := by
  let r := monus (monus N m) (succ i)
  have h1 : Γ ⊢[PRAAx] N ≐ m + (succ i + r) :=
    (eq_add_of_le hm).eqTrans (congrAdd (.eqRefl m) (eq_add_of_le hi))
  have h2 : Γ ⊢[PRAAx] m + (succ i + r) ≐ succ (m + i) + r :=
    (congrAdd (.eqRefl m) (congrAdd (succ_eq_add_one i) (.eqRefl r))).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] m + ((i + one) + r) ≐ ((m + i) + one) + r).eqTrans
        (congrAdd (succ_eq_add_one (m + i)).eqSymm (.eqRefl r)))
  exact le_of_eq_add (h1.eqTrans h2)

private theorem add_lt_add_left_local {m i k : PTm n}
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] lt (m + i) (m + k) := by
  let r := monus k (succ i)
  have h1 : Γ ⊢[PRAAx] m + k ≐ m + (succ i + r) :=
    congrAdd (.eqRefl m) (eq_add_of_le hi)
  have h2 : Γ ⊢[PRAAx] m + (succ i + r) ≐ succ (m + i) + r :=
    (congrAdd (.eqRefl m) (congrAdd (succ_eq_add_one i) (.eqRefl r))).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] m + ((i + one) + r) ≐ ((m + i) + one) + r).eqTrans
        (congrAdd (succ_eq_add_one (m + i)).eqSymm (.eqRefl r)))
  exact le_of_eq_add (h1.eqTrans h2)

private def fstB : PTm 2 := fstT (var 1)
private def sndB : PTm 2 := sndT (var 1)

private theorem fstB_at (i a b : PTm n) :
    Γ ⊢[PRAAx] inst2 fstB i (pairT a b) ≐ a := by
  simp only [fstB, inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_one]
  exact fst_pair a b

private theorem sndB_at (i a b : PTm n) :
    Γ ⊢[PRAAx] inst2 sndB i (pairT a b) ≐ b := by
  simp only [sndB, inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_one]
  exact snd_pair a b

private theorem off_diagonal_body_at (k i D : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB diagonalBody) i (pairT k D) ≐ cell D (k + i) (k + i) := by
  have h := offset_at (Γ := Γ) diagonalBody k i D
  rw [diagonal_body_at] at h
  exact h

theorem diagSplit_belowZeros (a b d k N : PTm n) :
    Γ ⊢[PRAAx] belowZeros (diagSplit a b d k N) N := by
  unfold belowZeros
  ipra_enter [hr] using [subst_belowRow, subst_diagSplit]
  unfold belowRow
  ipra_enter [hc, hlt] with [hr]
    using [GaussianPolynomialDeterminantTerms.subst_cell, subst_diagSplit,
      GaussianTranslatedNonconstant.subst_recode, GaussianRationalHorner.subst_qzero]
  exact (recode_congr ((diagSplit_at _ _ _ _ _ (var 1) (var 0) hr hc).eqTrans
    (splitDiagEntry_ne _ _ _ _ (var 1) (var 0)
      (.impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 hlt.wk)))))).eqTrans
    (recode_eq qzero qzero_canonical)

theorem scalarDet_diagSplit_unit (a b k N : PTm n)
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx] scalarDet (diagSplit a b qone k N) N ≐ qone := by
  have hTri := upper_triangular_det (Γ := Γ) (diagSplit a b qone k N) N
    (diagSplit_belowZeros (Γ := Γ) a b qone k N)
  have hN : Γ ⊢[PRAAx] N ≐ (k + k) + monus N (k + k) := eq_add_of_le hk
  have hSplitFull : Γ ⊢[PRAAx]
      diagonalProduct (diagSplit a b qone k N) N ≐
        qmul
          (qmul (qprod diagonalBody k (diagSplit a b qone k N))
            (qprod (offB diagonalBody) k (pairT k (diagSplit a b qone k N))))
          (qprod (offB diagonalBody) (monus N (k + k))
            (pairT (k + k) (diagSplit a b qone k N))) := by
    unfold diagonalProduct
    exact (product_index_congr diagonalBody hN (.eqRefl _)).eqTrans
      ((product_split diagonalBody (k + k) (monus N (k + k)) (diagSplit a b qone k N)).eqTrans
        (qmul_congr (product_split diagonalBody k k (diagSplit a b qone k N)) (.eqRefl _)))
  have hTail : Γ ⊢[PRAAx]
      qprod (offB diagonalBody) (monus N (k + k)) (pairT (k + k) (diagSplit a b qone k N)) ≐ qone := by
    refine product_one_of_terms _ _ _ ?_
    unfold oneTerms
    ipra_enter [hi] with [hk]
      using [PTm.subst_monus, PTm.subst_add, subst_pairT, subst_diagSplit,
        GaussianRationalSyntheticDivision.subst_qone]
    have hBound := lt_add_of_lt_monus hk hi
    exact (off_diagonal_body_at (Syn.shift k + Syn.shift k) (var 0)
        (diagSplit (Syn.shift a) (Syn.shift b) qone (Syn.shift k) (Syn.shift N))).eqTrans
      ((diagSplit_at _ _ _ _ _ _ _ hBound hBound).eqTrans
        ((splitDiagEntry_eq _ _ _ _ _ _ (.eqRefl _)).eqTrans
          (splitDiagVal_tail _ _ _ _ _ (le_add_right _ _))))
  have hPref1 : Γ ⊢[PRAAx]
      qprod diagonalBody k (diagSplit a b qone k N) ≐ qprod fstB k (pairT a b) := by
    refine product_congr_bounded _ _ _ _ _ ?_
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hi] with [hk]
      using [PTm.subst_add, subst_diagSplit, GaussianRationalSyntheticDivision.subst_qone, subst_pairT]
    have hBound := lt_of_lt_of_le (lt_of_lt_of_le hi (le_add_right (Syn.shift k) (Syn.shift k))) hk
    exact ((diagSplit_at _ _ _ _ _ _ _ hBound hBound).eqTrans
      ((splitDiagEntry_eq _ _ _ _ _ _ (.eqRefl _)).eqTrans
        (splitDiagVal_lt _ _ _ _ _ hi))).eqTrans (fstB_at _ _ _).eqSymm
  have hPref2 : Γ ⊢[PRAAx]
      qprod (offB diagonalBody) k (pairT k (diagSplit a b qone k N)) ≐ qprod sndB k (pairT a b) := by
    refine product_congr_bounded _ _ _ _ _ ?_
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hi] with [hk]
      using [PTm.subst_add, subst_pairT, subst_diagSplit, GaussianRationalSyntheticDivision.subst_qone]
    have hMidLt := add_lt_add_left_local (m := Syn.shift k) hi
    have hBound := lt_of_lt_of_le hMidLt hk
    exact ((off_diagonal_body_at (Syn.shift k) (var 0)
        (diagSplit (Syn.shift a) (Syn.shift b) qone (Syn.shift k) (Syn.shift N))).eqTrans
      ((diagSplit_at _ _ _ _ _ _ _ hBound hBound).eqTrans
        ((splitDiagEntry_eq _ _ _ _ _ _ (.eqRefl _)).eqTrans
          (splitDiagVal_mid _ _ _ _ _ (le_add_right _ _) hMidLt)))).eqTrans (sndB_at _ _ _).eqSymm
  have hPrefOne : Γ ⊢[PRAAx] qprod (multiplyBody fstB sndB) k (pairT a b) ≐ qone := by
    refine product_one_of_terms _ _ _ ?_
    unfold oneTerms
    ipra_enter [hi] with [hab]
      using [subst_pairT, GaussianRationalSyntheticDivision.subst_qone, GaussianRationalHorner.subst_qmul]
    exact (qmul_congr (fstB_at _ _ _) (sndB_at _ _ _)).eqTrans hab
  have hPref : Γ ⊢[PRAAx]
      qmul (qprod diagonalBody k (diagSplit a b qone k N))
        (qprod (offB diagonalBody) k (pairT k (diagSplit a b qone k N))) ≐ qone :=
    (qmul_congr hPref1 hPref2).eqTrans
      ((product_multiply fstB sndB k (pairT a b)).eqSymm.eqTrans hPrefOne)
  exact hTri.eqTrans (hSplitFull.eqTrans
    ((qmul_congr hPref hTail).eqTrans (qmul_one_right qone qone_canonical)))

theorem scalarDet_diagSplit_prime (p k N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx]
      scalarDet (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N ≐
        qone :=
  scalarDet_diagSplit_unit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) k N
    (qmul_naturalPoint_ofGaussian_oneCode hp) hk

theorem coded_split_neighbor_det (p k G N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx]
      scalarDet
        (pull G (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) N ≐
        scalarDet G N := by
  have hDet := scalarDet_diagSplit_prime p k N hp hk
  have hUn : Γ ⊢[PRAAx]
      qmul (point (scalarDet (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N))
        (scalarDet (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) ≐
        qone :=
    (qmul_congr ((point_congr hDet).eqTrans point_one) hDet).eqTrans (qmul_one_right qone qone_canonical)
  exact coded_isometry_det_eq_of_unit_norm G _ _ N (same_refl _ N N) hUn

theorem coded_split_neighbor_detDisc (p k G N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx]
      detDisc
        (pull G (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) N ≐
        detDisc G N :=
  detDisc_of_scalarDet_eq _ G N (coded_split_neighbor_det p k G N hp hk)

theorem coded_split_neighbor_package (p k G N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hForm : Γ ⊢[PRAAx] splitNeighborForm p k G N)
    (hSA : Γ ⊢[PRAAx] same (adjoint G N N) G N N) :
    let X := diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N
    let G' := pull G X N
    Γ ⊢[PRAAx]
      matIntegral p G' N N ⋏
      (same (adjoint G' N N) G' N N ⋏
       (scalarDet G' N ≐ scalarDet G N ⋏
        detDisc G' N ≐ detDisc G N)) := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  exact .andI (coded_split_neighbor hp hForm)
    (.andI (self_adjoint_pull _ hSA)
      (.andI (coded_split_neighbor_det p k G N hp1 hk)
        (coded_split_neighbor_detDisc p k G N hp1 hk)))

theorem coded_split_neighbor_det_positive (p k G N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hPos : Γ ⊢[PRAAx] positive (scalarDet G N)) :
    Γ ⊢[PRAAx]
      positive
        (scalarDet
          (pull G (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) N) :=
  positive_congr (coded_split_neighbor_det p k G N hp hk).eqSymm hPos

theorem coded_split_neighbor_discriminant_coprime (p k G N r : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hCop : Γ ⊢[PRAAx] neg (rem (detDisc G N) r ≐ zero)) :
    Γ ⊢[PRAAx]
      neg
        (rem
          (detDisc
            (pull G (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) N)
          r ≐ zero) := by
  have hDisc := coded_split_neighbor_detDisc p k G N hp hk
  exact .impI (.impE hCop.wk ((congrAp2 remF hDisc.wk (.eqRefl r)).eqSymm.eqTrans Prf.hyp0))

end SplitNeighborDeterminant

section TowerSplitNeighborPackages

theorem tower_lattice_self_adjoint (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    Γ ⊢[PRAAx] same (adjoint (towerLattice s e) N N) (towerLattice s e) N N := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let x0 := pairT s e
  let N := two * phi q
  have hAlpha : Γ ⊢[PRAAx] inst1 towerAlpha x0 ≐ succ (succ (succ s)) := by
    simp only [towerAlpha, inst1, PTm.subst_succ, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (congrSucc (congrSucc (fst_pair s e)))
  have hBeta : Γ ⊢[PRAAx] inst1 towerBeta x0 ≐ succ e := by
    simp only [towerBeta, inst1, PTm.subst_succ, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (snd_pair s e)
  have hCond : Γ ⊢[PRAAx] conductor (inst1 towerAlpha x0) (inst1 towerBeta x0) ≐ q := by
    refine Prf.eqTrans ?_ (tower_conductor s e).eqSymm
    ipra_congr (conductor (var 0) (var 1) : PTm 2) with [hAlpha, hBeta] using [subst_conductor]
  have hPhi : Γ ⊢[PRAAx] phi (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)) ≐ phi q := by
    ipra_congr (phi (var 0) : PTm 1) with [hCond] using [phi]
  have hN : Γ ⊢[PRAAx] two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0 ≐ N :=
    congrMul (.eqRefl two) ((degree_totient towerAlpha towerBeta x0).eqTrans hPhi)
  have hPair := general_lattice_inverse_pair (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) x0
    (bases_guard (Γ := Γ) (num 5) x0)
  exact self_adjoint_congr_dim hN hPair.andE₂.andE₂.andE₂.andE₁

theorem tower_split_neighbor_package_of_room (s e p k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p)
    (hk : Γ ⊢[PRAAx] le (k + k) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hForm : Γ ⊢[PRAAx]
      splitNeighborForm p k (towerLattice s e) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    let N := two * phi q
    let G' := pull K (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N
    Γ ⊢[PRAAx]
      matIntegral p G' N N ⋏
      (same (adjoint G' N N) G' N N ⋏
       (scalarDet G' N ≐ scalarDet K N ⋏
        (detDisc G' N ≐ detDisc K N ⋏
         neg (rem (detDisc G' N) p ≐ zero)))) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let K := towerLattice s e
  let N := two * phi q
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hPkg := coded_split_neighbor_package p k K N hp hk hForm (tower_lattice_self_adjoint s e)
  have hCopK := ordinary_tower_discriminant_coprime_of_room s e p hp hRoom
  have hCopG' := coded_split_neighbor_discriminant_coprime p k K N p hp1 hk hCopK
  exact .andI hPkg.andE₁
    (.andI hPkg.andE₂.andE₁
      (.andI hPkg.andE₂.andE₂.andE₁
        (.andI hPkg.andE₂.andE₂.andE₂ hCopG')))

theorem tower_split_neighbor_hensel_of_room (s e p k m F r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p)
    (hk : Γ ⊢[PRAAx] le (k + k) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hForm : Γ ⊢[PRAAx]
      splitNeighborForm p k (towerLattice s e) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hFcan : Γ ⊢[PRAAx]
      canonicalCells F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hFint : Γ ⊢[PRAAx]
      matIntegral p F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hInit : Γ ⊢[PRAAx]
      matDivisible p m
        (matSub
          (pull
            (pull (towerLattice s e)
              (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k
                (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            F (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (towerLattice s e)
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let N := two * phi q
    let d := num 9239 * q
    let G' := pull K (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N
    let Fr := henselLiftOfApprox p d m A G' K F N r
    Γ ⊢[PRAAx]
      matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      (matIntegral p Fr N N ⋏
       (matDivisible p m (matSub Fr F N N) N N ⋏
        (matIntegral p G' N N ⋏
         (scalarDet G' N ≐ scalarDet K N ⋏
          neg (rem (detDisc G' N) p ≐ zero))))) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let K := towerLattice s e
  let N := two * phi q
  let G' := pull K (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N
  have hPkg := tower_split_neighbor_package_of_room s e p k hp hRoom hk hForm
  have hLift := tower_conductor_hensel_at_precision_of_room s e p m G' F r hp hm hRoom
    hPkg.andE₂.andE₁ hFcan hFint hInit
  exact .andI hLift.andE₁
    (.andI hLift.andE₂.andE₁
      (.andI hLift.andE₂.andE₂
        (.andI hPkg.andE₁
          (.andI hPkg.andE₂.andE₂.andE₁ hPkg.andE₂.andE₂.andE₂.andE₂))))

end TowerSplitNeighborPackages

#print axioms coded_isometry_symm_of_scaled_inv
#print axioms coded_isometry_det_eq_of_unit_norm
#print axioms coded_automorphism_det_norm_one_of_rank
#print axioms scalarDet_diagSplit_unit
#print axioms scalarDet_diagSplit_prime
#print axioms coded_split_neighbor_package
#print axioms coded_split_neighbor_det_positive
#print axioms tower_split_neighbor_package_of_room
#print axioms tower_split_neighbor_hensel_of_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedSplitNeighborDeterminant

