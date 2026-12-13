import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedShellBounds

/-!
# Exact Tower Diagonals, Uniform Constant Automorphism Box, and Split-Neighbor Search Boxes

Extends `SpreadCodedShellBounds` and `SpreadCodedSplitNeighborDeterminant` with:
1. Exact closed-form diagonal evaluations for `ppForm`, `ppInv`, `iterForm`, `iterInv`,
   `generalLattice`, `generalLatticeInv`, `towerLattice`, and `towerLatticeInv`, together with
   positivity and injectivity of `naturalPoint`.
2. Determinant nonvanishing (`neg (scalarDet G N ≐ qzero)`), automorphism determinant-norm-one
   (`|det U|² = 1`), and explicit `O(N³)` coded left inverses for any lattice with a scaled inverse
   (`A G = d I`, `1 ≤ d`), specialized to `towerLattice s e` and its split neighbors.
3. The **uniform constant automorphism entry bound** `|U_ij| ≤ 123` (independent of `s, e`) for
   every canonical integer automorphism `U` of `towerLattice s e` at arbitrary rank `N = 2 φ(q)`.
4. Explicit diagonal upper caps and polynomial-in-`p` finite integer search boxes (`|X_ij| < 124 p`
   for `tower ↔ split` integer isometries and `|U_ij| < 124 p²` for split-neighbor integer
   automorphisms), independent of `s, e`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerBoxes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open ComplexLogarithmRemainder
  (oneCode code scale mul eval_re_code eval_im_code)
open GaussianDominantPairAlgebra (scalar_representation_cross)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_zero positive_one positive_add positive_multiply
   positive_from_representation)
open GaussianRationalConjugation
  (point point_congr point_one)
open GaussianRationalFiniteProduct
  (qprod product_zero product_succ product_congr_bounded)
open GaussianRationalHorner
  (qzero qadd qmul qmul_canonical canonical canonical_congr ofGaussian ofGaussian_canonical represents
   represents_congr subst_qzero subst_qadd subst_qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalNaturalScale
  (naturalPoint natural_point_zero natural_point_one natural_point_add natural_point_mul
   natural_point_represents subst_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision
  (qone qone_canonical qzero_canonical qmul_congr qsub_congr qadd_congr
   qmul_zero_left qmul_zero_right subst_qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_zero_right)
open GaussianRootAlgebra
  (equal equal_of_values equal_refl re_scale im_scale re_one im_one)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup weight_upper)
open GaussianScalarTriangularDeterminant
  (belowZeros belowRow subst_belowRow diagonalBody diagonalProduct upper_triangular_det)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr subst_recode)
open RationalGaussianEmbedding (native)
open RationalNormalForm (denominator_positive positive_integer_cancel)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadCodedCyclotomicGramInverse
  (idMat scaleDiag primeBlock primeInv ppForm ppInv iterWidth iterModulus iterForm iterInv
   iter_spec primeBlock_at primeInv_at ordinaryLattice towerAlpha towerBeta towerLattice
   subst_idMat subst_scaleDiag subst_primeBlock subst_primeInv subst_ppForm subst_ppInv
   subst_iterWidth subst_iterForm subst_iterInv
   iterWidth_zero iterWidth_succ iterForm_zero iterForm_succ iterInv_zero iterInv_succ)
open SpreadCodedKroneckerDeterminant
  (kron isKron kron_isKron isKron_at adjBlock subst_kron subst_adjBlock)
open SpreadCodedLatticeGeometry
  (diagSplit splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail
   splitDiagVal_congr_args pull_diagSplit_at)
open SpreadCodedMatrixAlgebra
  (matScale matId matScale_at matScale_congr matScale_mul matScale_one matId_at matId_canonical
   canonicalCells rightMap_canonical same_refl adjoint_id rightMap_id_left rightMap_scale_left
   rightMap_scale_right subst_matId subst_matScale)
open SpreadCodedShellBounds
  (natVal positive_cancel_natural intCell_eq_naturalPoint_of_positive int_box_of_positive_sub
   tower_lattice_inverse_pair_exact tower_lattice_isometry_bound
   tower_lattice_integer_automorphism_box tower_split_neighbor_isometry_bound)
open SpreadCodedSplitNeighborDeterminant
  (scalarDet_of_same scalarDet_rightMap coded_automorphism_det_norm_one
   coded_split_neighbor_det)
open SpreadCodedTowerHenselSeed
  (generalLattice generalLatticeInv towerLatticeInv general_lattice_inverse_pair
   qmul_naturalPoint_ofGaussian_oneCode point_naturalPoint point_ofGaussian_oneCode)
open SpreadMatrixTrace (same read chain flip pre post assoc reverse_product subst_same)
open SpreadNeighborOrdinaryBlock
  (lt_two_cases block block00 block11)
open SpreadNeighborOrdinaryConductor
  (bases exponents bases_guard conductor tower_conductor tower_totient
   degree_totient power_product subst_conductor)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Natural-Point Positivity, Injectivity, and Exact Lattice Diagonals -/

section ExactLatticeDiagonals

theorem positive_naturalPoint (a : PTm n) : Γ ⊢[PRAAx] positive (naturalPoint a) := by
  have hVal : Γ ⊢[PRAAx] equal (scale a oneCode) (native (ZT.ofNat a)) := by
    apply equal_of_values
    · simp only [re_scale, re_one, native, eval_re_code, ZT.toZ_ofNat]; ring
    · simp only [im_scale, im_one, native, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring
  exact positive_from_representation (naturalPoint a) a one
    (ofGaussian_canonical (scale a oneCode) one (le_refl one)) (le_refl one)
    (represents_congr (.eqRefl _) hVal (.eqRefl one) (natural_point_represents a))

theorem positive_ofGaussian_oneCode {p : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] positive (ofGaussian oneCode p) := by
  have hVal : Γ ⊢[PRAAx] equal oneCode (native (ZT.ofNat one)) := by
    apply equal_of_values
    · simp only [re_one, native, eval_re_code, ZT.toZ_ofNat, Q.mk_one, map_one]
    · simp only [im_one, native, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  exact positive_from_representation (ofGaussian oneCode p) one p
    (ofGaussian_canonical oneCode p hp) hp
    (represents_congr (.eqRefl _) hVal (.eqRefl p) (GaussianRationalHorner.ofGaussian_represents oneCode p hp))

theorem naturalPoint_inj {a b : PTm n}
    (h : Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b) :
    Γ ⊢[PRAAx] a ≐ b := by
  have hRa := natural_point_represents (Γ := Γ) a
  have hRb := represents_congr h.eqSymm (equal_refl _) (.eqRefl one) (natural_point_represents (Γ := Γ) b)
  have hCross := scalar_representation_cross (fstT (naturalPoint a))
    (ComplexLogarithmRemainder.re (scale a oneCode))
    (ComplexLogarithmRemainder.re (scale b oneCode)) one one hRa.andE₁ hRb.andE₁
  apply deriveNat
  have e := ZT.toZ_eq hCross
  simp only [re_scale, re_one, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at e
  linear_combination e

theorem natVal_naturalPoint (a : PTm n) : Γ ⊢[PRAAx] natVal (naturalPoint a) ≐ a :=
  naturalPoint_inj
    (intCell_eq_naturalPoint_of_positive (SpreadCodedKroneckerDeterminant.isIntCell_natural a)
      (positive_naturalPoint a)).eqSymm

private theorem qsub_qadd_cancel_left {a b : PTm n}
    (_ha : Γ ⊢[PRAAx] canonical a) (hb : Γ ⊢[PRAAx] canonical b) :
    Γ ⊢[PRAAx] qsub (qadd a b) a ≐ b := by
  ipra_gauss_eq with [_ha, hb]

theorem positive_qsub_naturalPoint_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (naturalPoint a)) := by
  have hb : Γ ⊢[PRAAx] b ≐ a + monus b a := eq_add_of_le h
  have hNb : Γ ⊢[PRAAx] naturalPoint b ≐ naturalPoint (a + monus b a) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [hb] using [subst_naturalPoint]
  have hCa : Γ ⊢[PRAAx] canonical (naturalPoint a) :=
    ofGaussian_canonical (scale a oneCode) one (le_refl one)
  have hCm : Γ ⊢[PRAAx] canonical (naturalPoint (monus b a)) :=
    ofGaussian_canonical (scale (monus b a) oneCode) one (le_refl one)
  have hSub : Γ ⊢[PRAAx] qsub (naturalPoint b) (naturalPoint a) ≐ naturalPoint (monus b a) :=
    (qsub_congr (hNb.eqTrans (natural_point_add a (monus b a)).eqSymm) (.eqRefl _)).eqTrans
      (qsub_qadd_cancel_left hCa hCm)
  exact positive_congr hSub.eqSymm (positive_naturalPoint (monus b a))

theorem one_le_pw {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) (e : PTm n) :
    Γ ⊢[PRAAx] le one (pw a e) := by
  ipra_induct e using [pw, subst_ap2]
  · exact le_congr (.eqRefl one) (pw_zero a).eqSymm (le_refl one)
  · ipra_step [ih] with [ha] using [pw, subst_ap2]
    exact le_congr (.eqRefl one) (pw_succ (Syn.shift a) (var 0)).eqSymm (Common.one_le_mul _ _ ih ha)

theorem kron_quo_lt {i m1 m2 : PTm n}
    (hm2 : Γ ⊢[PRAAx] le one m2) (hi : Γ ⊢[PRAAx] lt i (m1 * m2)) :
    Γ ⊢[PRAAx] lt (quo i m2) m1 :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le hm2) (lt_congr (.eqRefl i) (mul_comm m1 m2) hi)

theorem kron_rem_lt {i m2 : PTm n} (hm2 : Γ ⊢[PRAAx] le one m2) :
    Γ ⊢[PRAAx] lt (rem i m2) m2 :=
  (div_mod_at (x := i) (Common.pos_of_one_le hm2)).andE₂

theorem kron_diag_at (A B m1 m2 i : PTm n) (hi : Γ ⊢[PRAAx] lt i (m1 * m2)) :
    Γ ⊢[PRAAx] cell (kron A B m1 m1 m2 m2) i i ≐
      qmul (cell A (quo i m2) (quo i m2)) (cell B (rem i m2) (rem i m2)) :=
  isKron_at (kron_isKron A B m1 m1 m2 m2) hi hi

theorem idMat_diag {t i : PTm n} (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] cell (idMat t) i i ≐ naturalPoint one := by
  unfold idMat
  exact (diagonal_lookup qone t t i i hi hi).eqTrans
    ((qmul_congr (delta_equal i i (.eqRefl i)) (weight_upper qone t i hi)).eqTrans
      ((qmul_one_right qone qone_canonical).eqTrans natural_point_one.eqSymm))

theorem scaleDiag_diag {t i : PTm n} (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] cell (scaleDiag t) i i ≐ naturalPoint t := by
  unfold scaleDiag
  exact (diagonal_lookup (naturalPoint t) t t i i hi hi).eqTrans
    ((qmul_congr (delta_equal i i (.eqRefl i)) (weight_upper (naturalPoint t) t i hi)).eqTrans
      ((qmul_commutative qone (naturalPoint t)).eqTrans
        (qmul_one_right (naturalPoint t) (ofGaussian_canonical _ one (le_refl one)))))

theorem ppForm_diag {p e i : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pw p e * pred p)) :
    Γ ⊢[PRAAx] cell (ppForm p e) i i ≐ naturalPoint (pw p e * pred p) := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp
  have hPredPos : Γ ⊢[PRAAx] le one (pred p) :=
    Order.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_one_le hp1) hp)
  have hQ := kron_quo_lt hPredPos hi
  have hR := kron_rem_lt (i := i) hPredPos
  unfold ppForm
  exact (kron_diag_at (scaleDiag (pw p e)) (primeBlock p) (pw p e) (pred p) i hi).eqTrans
    ((qmul_congr (scaleDiag_diag hQ)
      ((primeBlock_at p (rem i (pred p)) (rem i (pred p)) hR hR).eqTrans
        (sel_one (eqb_of_eq (.eqRefl _))))).eqTrans
      (natural_point_mul (pw p e) (pred p)))

private theorem qadd_qone_qone : Γ ⊢[PRAAx] qadd qone qone ≐ naturalPoint two := by
  have hTwo : Γ ⊢[PRAAx] one + one ≐ (two : PTm n) := by ipra_ring
  refine (qadd_congr natural_point_one.eqSymm natural_point_one.eqSymm).eqTrans
    ((natural_point_add one one).eqTrans ?_)
  ipra_congr (naturalPoint (var 0) : PTm 1) with [hTwo] using [subst_naturalPoint]

theorem ppInv_diag {p e i : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pw p e * pred p)) :
    Γ ⊢[PRAAx] cell (ppInv p e) i i ≐ naturalPoint two := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp
  have hPredPos : Γ ⊢[PRAAx] le one (pred p) :=
    Order.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_one_le hp1) hp)
  have hQ := kron_quo_lt hPredPos hi
  have hR := kron_rem_lt (i := i) hPredPos
  unfold ppInv
  have hPrime := (primeInv_at p (rem i (pred p)) (rem i (pred p)) hR hR).eqTrans
    ((qadd_congr (delta_equal _ _ (.eqRefl _)) (.eqRefl qone)).eqTrans qadd_qone_qone)
  have hOneMul : Γ ⊢[PRAAx] one * two ≐ (two : PTm n) := one_mul two
  refine (kron_diag_at (idMat (pw p e)) (primeInv p) (pw p e) (pred p) i hi).eqTrans
    ((qmul_congr (idMat_diag hQ) hPrime).eqTrans ((natural_point_mul one two).eqTrans ?_))
  ipra_congr (naturalPoint (var 0) : PTm 1) with [hOneMul] using [subst_naturalPoint]

private def iterFormDiagProp (P E : PTm 2) (k x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (iterWidth P E k x)) ⟶
    cell (Syn.shift (iterForm P E k x)) (var 0) (var 0) ≐
      naturalPoint (Syn.shift (iterWidth P E k x)))

private def iterInvDiagProp (P E : PTm 2) (k x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (iterWidth P E k x)) ⟶
    cell (Syn.shift (iterInv P E k x)) (var 0) (var 0) ≐
      naturalPoint (Syn.shift (pw two k)))

private theorem subst_iterFormDiagProp {m : ℕ} (σ : Fin n → PTm m) (P E : PTm 2) (k x : PTm n) :
    (iterFormDiagProp P E k x).subst σ =
      iterFormDiagProp P E (Syn.subst σ k) (Syn.subst σ x) := by
  unfold iterFormDiagProp
  have hW : Syn.subst (Syn.up σ) (Syn.shift (iterWidth P E k x)) =
      Syn.shift (iterWidth P E (Syn.subst σ k) (Syn.subst σ x)) := by
    rw [Syn.subst_shift]
    calc Syn.subst (fun i => Syn.up σ i.succ) (iterWidth P E k x)
        = Syn.subst (fun i => Syn.shift (σ i)) (iterWidth P E k x) := rfl
      _ = Syn.shift (Syn.subst σ (iterWidth P E k x)) := (Syn.shift_subst σ _).symm
      _ = _ := by rw [subst_iterWidth]
  have hF : Syn.subst (Syn.up σ) (Syn.shift (iterForm P E k x)) =
      Syn.shift (iterForm P E (Syn.subst σ k) (Syn.subst σ x)) := by
    rw [Syn.subst_shift]
    calc Syn.subst (fun i => Syn.up σ i.succ) (iterForm P E k x)
        = Syn.subst (fun i => Syn.shift (σ i)) (iterForm P E k x) := rfl
      _ = Syn.shift (Syn.subst σ (iterForm P E k x)) := (Syn.shift_subst σ _).symm
      _ = _ := by rw [subst_iterForm]
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, Syn.subst_var, Syn.up_zero,
    subst_cell, subst_naturalPoint, hW, hF]

private theorem subst_iterInvDiagProp {m : ℕ} (σ : Fin n → PTm m) (P E : PTm 2) (k x : PTm n) :
    (iterInvDiagProp P E k x).subst σ =
      iterInvDiagProp P E (Syn.subst σ k) (Syn.subst σ x) := by
  unfold iterInvDiagProp
  have hW : Syn.subst (Syn.up σ) (Syn.shift (iterWidth P E k x)) =
      Syn.shift (iterWidth P E (Syn.subst σ k) (Syn.subst σ x)) := by
    rw [Syn.subst_shift]
    calc Syn.subst (fun i => Syn.up σ i.succ) (iterWidth P E k x)
        = Syn.subst (fun i => Syn.shift (σ i)) (iterWidth P E k x) := rfl
      _ = Syn.shift (Syn.subst σ (iterWidth P E k x)) := (Syn.shift_subst σ _).symm
      _ = _ := by rw [subst_iterWidth]
  have hI : Syn.subst (Syn.up σ) (Syn.shift (iterInv P E k x)) =
      Syn.shift (iterInv P E (Syn.subst σ k) (Syn.subst σ x)) := by
    rw [Syn.subst_shift]
    calc Syn.subst (fun i => Syn.up σ i.succ) (iterInv P E k x)
        = Syn.subst (fun i => Syn.shift (σ i)) (iterInv P E k x) := rfl
      _ = Syn.shift (Syn.subst σ (iterInv P E k x)) := (Syn.shift_subst σ _).symm
      _ = _ := by rw [subst_iterInv]
  have hP : Syn.subst (Syn.up σ) (Syn.shift (pw two k)) =
      Syn.shift (pw two (Syn.subst σ k)) := by
    rw [Syn.subst_shift]
    calc Syn.subst (fun i => Syn.up σ i.succ) (pw two k)
        = Syn.subst (fun i => Syn.shift (σ i)) (pw two k) := rfl
      _ = Syn.shift (Syn.subst σ (pw two k)) := (Syn.shift_subst σ _).symm
      _ = _ := by simp only [pw, subst_ap2, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, Syn.subst_var, Syn.up_zero,
    subst_cell, subst_naturalPoint, hW, hI, hP]

private theorem natural_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

private theorem iterFormDiagProp_at {P E : PTm 2} {k x j : PTm n}
    (h : Γ ⊢[PRAAx] iterFormDiagProp P E k x)
    (hj : Γ ⊢[PRAAx] lt j (iterWidth P E k x)) :
    Γ ⊢[PRAAx] cell (iterForm P E k x) j j ≐ naturalPoint (iterWidth P E k x) := by
  unfold iterFormDiagProp at h
  ipra_elim h at j with [hj] using [subst_iterWidth, subst_iterForm, subst_cell, subst_naturalPoint]

private theorem iterInvDiagProp_at {P E : PTm 2} {k x j : PTm n}
    (h : Γ ⊢[PRAAx] iterInvDiagProp P E k x)
    (hj : Γ ⊢[PRAAx] lt j (iterWidth P E k x)) :
    Γ ⊢[PRAAx] cell (iterInv P E k x) j j ≐ naturalPoint (pw two k) := by
  unfold iterInvDiagProp at h
  ipra_elim h at j with [hj] using [subst_iterWidth, subst_iterInv, subst_cell, subst_naturalPoint, pw, subst_ap2]

theorem iterForm_diag (P E : PTm 2) (L x : PTm n)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (iterWidth P E L x)) ⟶
      cell (Syn.shift (iterForm P E L x)) (var 0) (var 0) ≐
        naturalPoint (Syn.shift (iterWidth P E L x))) := by
  change Γ ⊢[PRAAx] iterFormDiagProp P E L x
  ipra_binduct_upto L using [subst_iterFormDiagProp]
  · unfold iterFormDiagProp
    ipra_enter [hi] using [subst_iterWidth, subst_iterForm, subst_cell, subst_naturalPoint]
    have hw0 := iterWidth_zero (Γ := lt (var 0) (iterWidth P E zero (Syn.shift x)) :: Γ.map Fm.shift) P E (Syn.shift x)
    have hf0 := iterForm_zero (Γ := lt (var 0) (iterWidth P E zero (Syn.shift x)) :: Γ.map Fm.shift) P E (Syn.shift x)
    have hi1 : _ ⊢[PRAAx] lt (var 0) (one : PTm (n + 1)) := lt_congr (.eqRefl _) hw0 hi
    exact (cell_congr hf0 (.eqRefl _) (.eqRefl _)).eqTrans
      ((idMat_diag hi1).eqTrans (natural_congr hw0.eqSymm))
  · ipra_step [ih, hlt] using [subst_iterFormDiagProp]
    have hp0 := hBases.allOpen.wk2.impE hlt
    ipra_enter [hj] with [hp0, ih] using [subst_iterFormDiagProp, subst_iterWidth, subst_iterForm, subst_cell, subst_naturalPoint, subst_inst2]
    let x2 := Syn.shift (Syn.shift x)
    let p := inst2 P (var 1) x2
    let e := inst2 E (var 1) x2
    let w := iterWidth P E (var 1) x2
    let w' := pw p e * pred p
    have hp1 : _ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp0
    have hPredPos : _ ⊢[PRAAx] le one (pred p) :=
      Order.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_one_le hp1) hp0)
    have hw'Pos : _ ⊢[PRAAx] le one w' := Common.one_le_mul _ _ (one_le_pw hp1 e) hPredPos
    have hjMul := lt_congr (.eqRefl (var 0)) (iterWidth_succ P E (var 1) x2) hj
    have hQuo := kron_quo_lt hw'Pos hjMul
    have hRem := kron_rem_lt (i := var 0) hw'Pos
    have hIH := iterFormDiagProp_at ih hQuo
    exact (cell_congr (iterForm_succ P E (var 1) x2) (.eqRefl _) (.eqRefl _)).eqTrans
      ((kron_diag_at (iterForm P E (var 1) x2) (ppForm p e) w w' (var 0) hjMul).eqTrans
        ((qmul_congr hIH (ppForm_diag hp0 hRem)).eqTrans
          ((natural_point_mul w w').eqTrans (natural_congr (iterWidth_succ P E (var 1) x2).eqSymm))))

theorem iterForm_diag_at {P E : PTm 2} {L x i : PTm n}
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))))
    (hi : Γ ⊢[PRAAx] lt i (iterWidth P E L x)) :
    Γ ⊢[PRAAx] cell (iterForm P E L x) i i ≐ naturalPoint (iterWidth P E L x) := by
  have h := iterForm_diag P E L x hBases
  ipra_elim h at i with [hi] using [subst_iterWidth, subst_iterForm, subst_cell, subst_naturalPoint]

theorem iterInv_diag (P E : PTm 2) (L x : PTm n)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (iterWidth P E L x)) ⟶
      cell (Syn.shift (iterInv P E L x)) (var 0) (var 0) ≐
        naturalPoint (Syn.shift (pw two L))) := by
  change Γ ⊢[PRAAx] iterInvDiagProp P E L x
  ipra_binduct_upto L using [subst_iterInvDiagProp]
  · unfold iterInvDiagProp
    ipra_enter [hi] using [subst_iterWidth, subst_iterInv, subst_cell, subst_naturalPoint, pw, subst_ap2]
    have hw0 := iterWidth_zero (Γ := lt (var 0) (iterWidth P E zero (Syn.shift x)) :: Γ.map Fm.shift) P E (Syn.shift x)
    have hg0 := iterInv_zero (Γ := lt (var 0) (iterWidth P E zero (Syn.shift x)) :: Γ.map Fm.shift) P E (Syn.shift x)
    have hi1 : _ ⊢[PRAAx] lt (var 0) (one : PTm (n + 1)) := lt_congr (.eqRefl _) hw0 hi
    exact (cell_congr hg0 (.eqRefl _) (.eqRefl _)).eqTrans
      ((idMat_diag hi1).eqTrans (natural_congr (pw_zero two).eqSymm))
  · ipra_step [ih, hlt] using [subst_iterInvDiagProp]
    have hp0 := hBases.allOpen.wk2.impE hlt
    ipra_enter [hj] with [hp0, ih]
      using [subst_iterInvDiagProp, subst_iterWidth, subst_iterInv, subst_cell, subst_naturalPoint, pw, subst_ap2, subst_inst2]
    let x2 := Syn.shift (Syn.shift x)
    let p := inst2 P (var 1) x2
    let e := inst2 E (var 1) x2
    let w := iterWidth P E (var 1) x2
    let w' := pw p e * pred p
    have hp1 : _ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp0
    have hPredPos : _ ⊢[PRAAx] le one (pred p) :=
      Order.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_one_le hp1) hp0)
    have hw'Pos : _ ⊢[PRAAx] le one w' := Common.one_le_mul _ _ (one_le_pw hp1 e) hPredPos
    have hjMul := lt_congr (.eqRefl (var 0)) (iterWidth_succ P E (var 1) x2) hj
    have hQuo := kron_quo_lt hw'Pos hjMul
    have hRem := kron_rem_lt (i := var 0) hw'Pos
    have hIH := iterInvDiagProp_at ih hQuo
    exact (cell_congr (iterInv_succ P E (var 1) x2) (.eqRefl _) (.eqRefl _)).eqTrans
      ((kron_diag_at (iterInv P E (var 1) x2) (ppInv p e) w w' (var 0) hjMul).eqTrans
        ((qmul_congr hIH (ppInv_diag hp0 hRem)).eqTrans
          ((natural_point_mul (pw two (var 1)) two).eqTrans (natural_congr (pw_succ two (var 1)).eqSymm))))

theorem iterInv_diag_at {P E : PTm 2} {L x i : PTm n}
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))))
    (hi : Γ ⊢[PRAAx] lt i (iterWidth P E L x)) :
    Γ ⊢[PRAAx] cell (iterInv P E L x) i i ≐ naturalPoint (pw two L) := by
  have h := iterInv_diag P E L x hBases
  ipra_elim h at i with [hi] using [subst_iterWidth, subst_iterInv, subst_cell, subst_naturalPoint, pw, subst_ap2]

private theorem adjBlock_at_local (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell adjBlock i j ≐
      RationalArithmetic.select (eqb i j) (GaussianRationalMetric.qnegative (naturalPoint one))
        (RationalArithmetic.select i (naturalPoint (num 4620)) (naturalPoint two)) := by
  unfold adjBlock
  refine (GaussianRationalFiberVandermonde.table_lookup _ two two zero i j hi hj).eqTrans ?_
  simp only [RationalArithmetic.subst_select, subst_eqb,
    GaussianRationalMetric.subst_qnegative, subst_naturalPoint,
    PTm.subst_num, Syn.subst_var, ConciseIPRA.PTm.subst_zero, one, ConciseIPRA.PTm.subst_succ,
    two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

private theorem adjBlock_diag_zero :
    Γ ⊢[PRAAx] cell (adjBlock : PTm n) zero zero ≐ naturalPoint (num 4620) :=
  (adjBlock_at_local zero zero (by ipra_le!) (by ipra_le!)).eqTrans
    ((RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl zero))).eqTrans
      (RationalArithmetic.select_zero _ _ _ (.eqRefl zero)))

private theorem adjBlock_diag_one :
    Γ ⊢[PRAAx] cell (adjBlock : PTm n) one one ≐ naturalPoint two :=
  (adjBlock_at_local one one (by ipra_le!) (by ipra_le!)).eqTrans
    ((RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl one))).eqTrans
      (RationalArithmetic.select_one _ _ _ (.eqRefl one)))

theorem general_lattice_diag_bound (P E : PTm 2) (L x j : PTm n)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))))
    (hj : Γ ⊢[PRAAx] lt j (two * iterWidth P E L x)) :
    let W := iterWidth P E L x
    let K := generalLattice P E L x
    Γ ⊢[PRAAx]
      (cell K j j ≐ naturalPoint (natVal (cell K j j))) ⋏
      (positive (qsub (naturalPoint (num 4620 * W)) (cell K j j)) ⋏
       le (natVal (cell K j j)) (num 4620 * W)) := by
  intro W K
  have hPair := general_lattice_inverse_pair (Γ := Γ) P E L x hBases
  have hIntK : Γ ⊢[PRAAx] SpreadCodedKroneckerDeterminant.integerCells K (two * W) := hPair.andE₂.andE₁
  have hWpos : Γ ⊢[PRAAx] le one W := (iter_spec P E L x hBases).andE₁
  have hQ := kron_quo_lt hWpos hj
  have hR := kron_rem_lt (i := j) hWpos
  have hIter := iterForm_diag_at hBases hR
  have hKron : Γ ⊢[PRAAx] cell K j j ≐ qmul (cell block (quo j W) (quo j W)) (naturalPoint W) := by
    unfold K generalLattice
    exact (kron_diag_at block (iterForm P E L x) two W j hj).eqTrans (qmul_congr (.eqRefl _) hIter)
  have hBoundVal : Γ ⊢[PRAAx]
      (cell K j j ≐ naturalPoint (two * W)) ⋎ (cell K j j ≐ naturalPoint (num 4620 * W)) := by
    refine .orE (lt_two_cases hQ) ?_ ?_
    · refine .orI₁ (hKron.wk.eqTrans ((qmul_congr ?_ (.eqRefl _)).eqTrans (natural_point_mul two W)))
      exact (cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp0).eqTrans block00
    · refine .orI₂ (hKron.wk.eqTrans ((qmul_congr ?_ (.eqRefl _)).eqTrans (natural_point_mul (num 4620) W)))
      exact (cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp0).eqTrans block11
  have hPosK : Γ ⊢[PRAAx] positive (cell K j j) :=
    .orE hBoundVal
      (positive_congr Prf.hyp0.eqSymm (positive_naturalPoint _))
      (positive_congr Prf.hyp0.eqSymm (positive_naturalPoint _))
  have hNatEq := intCell_eq_naturalPoint_of_positive
    (SpreadCodedKroneckerDeterminant.integerCells_at hIntK hj hj) hPosK
  have hCapLe : Γ ⊢[PRAAx] le (natVal (cell K j j)) (num 4620 * W) := by
    refine .orE hBoundVal ?_ ?_
    · have hNat : ((cell K j j ≐ naturalPoint (two * W)) :: Γ) ⊢[PRAAx] natVal (cell K j j) ≐ two * W :=
        naturalPoint_inj (hNatEq.wk.eqSymm.eqTrans Prf.hyp0)
      exact le_congr hNat.eqSymm (.eqRefl _) (mul_le_mul_right W (by ipra_le!))
    · have hNat : ((cell K j j ≐ naturalPoint (num 4620 * W)) :: Γ) ⊢[PRAAx] natVal (cell K j j) ≐ num 4620 * W :=
        naturalPoint_inj (hNatEq.wk.eqSymm.eqTrans Prf.hyp0)
      exact le_congr hNat.eqSymm (.eqRefl _) (le_refl _)
  have hPosSub : Γ ⊢[PRAAx] positive (qsub (naturalPoint (num 4620 * W)) (cell K j j)) :=
    positive_congr (qsub_congr (.eqRefl _) hNatEq.eqSymm) (positive_qsub_naturalPoint_of_le hCapLe)
  exact .andI hNatEq (.andI hPosSub hCapLe)

theorem general_lattice_inv_diag_bound (P E : PTm 2) (L x i : PTm n)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))))
    (hi : Γ ⊢[PRAAx] lt i (two * iterWidth P E L x)) :
    let A := generalLatticeInv P E L x
    Γ ⊢[PRAAx]
      (cell A i i ≐ naturalPoint (natVal (cell A i i))) ⋏
      (positive (qsub (naturalPoint (num 4620 * pw two L)) (cell A i i)) ⋏
       le (natVal (cell A i i)) (num 4620 * pw two L)) := by
  intro A
  let W := iterWidth P E L x
  have hPair := general_lattice_inverse_pair (Γ := Γ) P E L x hBases
  have hIntA : Γ ⊢[PRAAx] SpreadCodedKroneckerDeterminant.integerCells A (two * W) :=
    hPair.andE₂.andE₂.andE₁
  have hWpos : Γ ⊢[PRAAx] le one W := (iter_spec P E L x hBases).andE₁
  have hQ := kron_quo_lt hWpos hi
  have hR := kron_rem_lt (i := i) hWpos
  have hIter := iterInv_diag_at hBases hR
  have hKron : Γ ⊢[PRAAx] cell A i i ≐ qmul (cell adjBlock (quo i W) (quo i W)) (naturalPoint (pw two L)) := by
    unfold A generalLatticeInv
    exact (kron_diag_at adjBlock (iterInv P E L x) two W i hi).eqTrans (qmul_congr (.eqRefl _) hIter)
  have hBoundVal : Γ ⊢[PRAAx]
      (cell A i i ≐ naturalPoint (num 4620 * pw two L)) ⋎
      (cell A i i ≐ naturalPoint (two * pw two L)) := by
    refine .orE (lt_two_cases hQ) ?_ ?_
    · refine .orI₁ (hKron.wk.eqTrans ((qmul_congr ?_ (.eqRefl _)).eqTrans (natural_point_mul (num 4620) (pw two L))))
      exact (cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp0).eqTrans adjBlock_diag_zero
    · refine .orI₂ (hKron.wk.eqTrans ((qmul_congr ?_ (.eqRefl _)).eqTrans (natural_point_mul two (pw two L))))
      exact (cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp0).eqTrans adjBlock_diag_one
  have hPosA : Γ ⊢[PRAAx] positive (cell A i i) :=
    .orE hBoundVal
      (positive_congr Prf.hyp0.eqSymm (positive_naturalPoint _))
      (positive_congr Prf.hyp0.eqSymm (positive_naturalPoint _))
  have hNatEq := intCell_eq_naturalPoint_of_positive
    (SpreadCodedKroneckerDeterminant.integerCells_at hIntA hi hi) hPosA
  have hCapLe : Γ ⊢[PRAAx] le (natVal (cell A i i)) (num 4620 * pw two L) := by
    refine .orE hBoundVal ?_ ?_
    · have hNat : ((cell A i i ≐ naturalPoint (num 4620 * pw two L)) :: Γ) ⊢[PRAAx]
          natVal (cell A i i) ≐ num 4620 * pw two L :=
        naturalPoint_inj (hNatEq.wk.eqSymm.eqTrans Prf.hyp0)
      exact le_congr hNat.eqSymm (.eqRefl _) (le_refl _)
    · have hNat : ((cell A i i ≐ naturalPoint (two * pw two L)) :: Γ) ⊢[PRAAx]
          natVal (cell A i i) ≐ two * pw two L :=
        naturalPoint_inj (hNatEq.wk.eqSymm.eqTrans Prf.hyp0)
      exact le_congr hNat.eqSymm (.eqRefl _) (mul_le_mul_right (pw two L) (by ipra_le!))
  have hPosSub : Γ ⊢[PRAAx] positive (qsub (naturalPoint (num 4620 * pw two L)) (cell A i i)) :=
    positive_congr (qsub_congr (.eqRefl _) hNatEq.eqSymm) (positive_qsub_naturalPoint_of_le hCapLe)
  exact .andI hNatEq (.andI hPosSub hCapLe)

private theorem tower_width_and_mod_eq (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let x0 := pairT s e
    (Γ ⊢[PRAAx] iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0 ≐ phi q) ∧
    (Γ ⊢[PRAAx] two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0 ≐ two * phi q) := by
  intro q x0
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
  have hW := (degree_totient towerAlpha towerBeta x0).eqTrans hPhi
  exact ⟨hW, congrMul (.eqRefl two) hW⟩

private theorem pw_two_five : Γ ⊢[PRAAx] pw two (num 5 : PTm n) ≐ num 32 := by
  have h0 : Γ ⊢[PRAAx] pw two (zero : PTm n) ≐ one := pw_zero two
  have h1 : Γ ⊢[PRAAx] pw two (one : PTm n) ≐ two :=
    (pw_succ two zero).eqTrans ((congrMul h0 (.eqRefl two)).eqTrans (one_mul two))
  have h2 : Γ ⊢[PRAAx] pw two (two : PTm n) ≐ num 4 :=
    (pw_succ two one).eqTrans ((congrMul h1 (.eqRefl two)).eqTrans (by ipra_ring))
  have h3 : Γ ⊢[PRAAx] pw two (num 3 : PTm n) ≐ num 8 :=
    (pw_succ two two).eqTrans ((congrMul h2 (.eqRefl two)).eqTrans (by ipra_ring))
  have h4 : Γ ⊢[PRAAx] pw two (num 4 : PTm n) ≐ num 16 :=
    (pw_succ two (num 3)).eqTrans ((congrMul h3 (.eqRefl two)).eqTrans (by ipra_ring))
  exact (pw_succ two (num 4)).eqTrans ((congrMul h4 (.eqRefl two)).eqTrans (by ipra_ring))

theorem tower_lattice_diag_bound (s e j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    Γ ⊢[PRAAx]
      (cell K j j ≐ naturalPoint (natVal (cell K j j))) ⋏
      (positive (qsub (naturalPoint (num 4620 * phi q)) (cell K j j)) ⋏
       le (natVal (cell K j j)) (num 4620 * phi q)) := by
  intro q K
  have hEqs := tower_width_and_mod_eq (Γ := Γ) s e
  have hj' := lt_congr (.eqRefl j) hEqs.2.eqSymm hj
  have hB := general_lattice_diag_bound bases (exponents towerAlpha towerBeta) (num 5) (pairT s e) j
    (bases_guard (num 5) (pairT s e)) hj'
  have hCapEq : Γ ⊢[PRAAx]
      num 4620 * iterWidth bases (exponents towerAlpha towerBeta) (num 5) (pairT s e) ≐
        num 4620 * phi q :=
    congrMul (.eqRefl (num 4620)) hEqs.1
  exact .andI hB.andE₁
    (.andI (positive_congr (qsub_congr (natural_congr hCapEq) (.eqRefl _)) hB.andE₂.andE₁)
      (le_congr (.eqRefl _) hCapEq hB.andE₂.andE₂))

theorem tower_lattice_inv_diag_bound (s e i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let A := towerLatticeInv s e
    Γ ⊢[PRAAx]
      (cell A i i ≐ naturalPoint (natVal (cell A i i))) ⋏
      (positive (qsub (naturalPoint (num 147840)) (cell A i i)) ⋏
       le (natVal (cell A i i)) (num 147840)) := by
  intro A
  have hEqs := tower_width_and_mod_eq (Γ := Γ) s e
  have hi' := lt_congr (.eqRefl i) hEqs.2.eqSymm hi
  have hB := general_lattice_inv_diag_bound bases (exponents towerAlpha towerBeta) (num 5) (pairT s e) i
    (bases_guard (num 5) (pairT s e)) hi'
  have hCapEq : Γ ⊢[PRAAx] num 4620 * pw two (num 5 : PTm n) ≐ num 147840 :=
    (congrMul (.eqRefl (num 4620)) pw_two_five).eqTrans (by ipra_ring)
  exact .andI hB.andE₁
    (.andI (positive_congr (qsub_congr (natural_congr hCapEq) (.eqRefl _)) hB.andE₂.andE₁)
      (le_congr (.eqRefl _) hCapEq hB.andE₂.andE₂))

end ExactLatticeDiagonals

/-! ## Section 2: Determinant Nonvanishing, Explicit Left Inverse, and Uniform Constant Box -/

section UniformConstantBox

private def constNatBody : PTm 2 := naturalPoint (var 1)

private theorem constNatBody_at (i d : PTm n) :
    Γ ⊢[PRAAx] inst2 constNatBody i d ≐ naturalPoint d := by
  simp only [constNatBody, inst2, subst_naturalPoint, Syn.subst_var, Matrix.cons_val_one]
  exact .eqRefl _

theorem scalarDet_matScale_id (d N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (matScale (naturalPoint d) (matId N) N N) N ≐ naturalPoint (pw d N) := by
  have hBelow : Γ ⊢[PRAAx] belowZeros (matScale (naturalPoint d) (matId N) N N) N := by
    unfold belowZeros
    ipra_enter [hr] using [subst_belowRow, subst_matScale, subst_matId, subst_naturalPoint]
    unfold belowRow
    ipra_enter [hc, hlt] with [hr] using [subst_cell, subst_matScale, subst_matId,
      subst_naturalPoint, subst_recode, subst_qzero]
    have hNe : _ ⊢[PRAAx] neg (var 1 ≐ var 0) :=
      .impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 hlt.wk))
    have hCell := (matScale_at (naturalPoint (Syn.shift (Syn.shift d)))
        (matId (Syn.shift (Syn.shift N))) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N))
        (var 1) (var 0) hr hc).eqTrans
      ((qmul_congr (.eqRefl _) ((matId_at _ _ _ hr hc).eqTrans (delta_unequal _ _ hNe))).eqTrans
        (qmul_zero_right _))
    exact (recode_congr hCell).eqTrans (recode_eq qzero qzero_canonical)
  have hTri := upper_triangular_det (Γ := Γ) _ N hBelow
  have hCong : Γ ⊢[PRAAx] diagonalProduct (matScale (naturalPoint d) (matId N) N N) N ≐
      qprod constNatBody N d := by
    unfold diagonalProduct
    refine product_congr_bounded _ _ N _ _ ?_
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hj] using [subst_matScale, subst_matId, subst_naturalPoint]
    have hD := (matScale_at (naturalPoint (Syn.shift d)) (matId (Syn.shift N))
        (Syn.shift N) (Syn.shift N) (var 0) (var 0) hj hj).eqTrans
      ((qmul_congr (.eqRefl _) ((matId_at _ _ _ hj hj).eqTrans (delta_equal _ _ (.eqRefl _)))).eqTrans
        (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))))
    exact hD.eqTrans (constNatBody_at (var 0) (Syn.shift d)).eqSymm
  have hPow : Γ ⊢[PRAAx] qprod constNatBody N d ≐ naturalPoint (pw d N) := by
    ipra_induct N using [GaussianRationalFiniteProduct.subst_qprod, subst_naturalPoint, pw, subst_ap2]
    · exact (product_zero constNatBody _).eqTrans
        (natural_point_one.eqSymm.eqTrans (natural_congr (pw_zero _).eqSymm))
    · ipra_step [ih] using [GaussianRationalFiniteProduct.subst_qprod, subst_naturalPoint, pw, subst_ap2]
      exact (product_succ constNatBody (var 0) (Syn.shift d)).eqTrans
        ((qmul_congr ih (constNatBody_at (var 0) (Syn.shift d))).eqTrans
          ((natural_point_mul _ _).eqTrans (natural_congr (pw_succ _ _).eqSymm)))
  exact hTri.eqTrans (hCong.eqTrans hPow)

theorem naturalPoint_ne_qzero {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] neg (naturalPoint a ≐ qzero) := by
  refine .impI ?_
  have ha0 : ((naturalPoint a ≐ qzero) :: Γ) ⊢[PRAAx] a ≐ zero :=
    naturalPoint_inj (Prf.hyp0.eqTrans natural_point_zero.eqSymm)
  exact lt_irrefl zero _ (le_congr (.eqRefl one) ha0 ha.wk)

theorem coded_det_nonzero_of_scaled_inv {G A d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] neg (scalarDet G N ≐ qzero) := by
  refine .impI ?_
  have hScaleDet := (scalarDet_matScale_id (Γ := ((scalarDet G N ≐ qzero) :: Γ)) d N).eqSymm.eqTrans
    (scalarDet_of_same _ _ N hAG.wk).eqSymm
  have hZero : ((scalarDet G N ≐ qzero) :: Γ) ⊢[PRAAx] naturalPoint (pw d N) ≐ qzero :=
    hScaleDet.eqTrans ((scalarDet_rightMap A G N).eqTrans
      ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _)))
  exact .impE (naturalPoint_ne_qzero (one_le_pw hd N)).wk hZero

theorem coded_automorphism_det_norm_one_of_scaled_inv {G A U d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hAuto : Γ ⊢[PRAAx] same (pull G U N) G N N) :
    Γ ⊢[PRAAx] qmul (point (scalarDet U N)) (scalarDet U N) ≐ qone :=
  coded_automorphism_det_norm_one G U N hAuto (coded_det_nonzero_of_scaled_inv hd hAG)

theorem coded_isometry_explicit_left_inverse {G' G A F d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hIso : Γ ⊢[PRAAx] same (pull G' F N) G N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let F_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N
    Γ ⊢[PRAAx] same (rightMap F_L F N N N) (matId N) N N := by
  intro F_L
  let invD := ofGaussian oneCode d
  let M := rightMap A (adjoint F N N) N N N
  have p1 : Γ ⊢[PRAAx] same (rightMap F_L F N N N)
      (matScale invD (rightMap (rightMap M G' N N N) F N N N) N N) N N :=
    rightMap_scale_left invD (rightMap M G' N N N) F N N N
  have p2 : Γ ⊢[PRAAx] same (rightMap (rightMap M G' N N N) F N N N)
      (rightMap A (pull G' F N) N N N) N N := by
    have a1 := assoc (Γ := Γ) M G' F N N N N
    have a2 := assoc (Γ := Γ) A (adjoint F N N) (rightMap G' F N N N) N N N N
    exact chain a1 a2
  have p3 := pre (Γ := Γ) A N hIso
  have hMain := chain p1 (chain (matScale_congr (.eqRefl invD) (chain p2 p3))
    (matScale_congr (.eqRefl invD) hAG))
  have p4 := matScale_mul (Γ := Γ) invD (naturalPoint d) (matId N) N N
  have hMul : Γ ⊢[PRAAx] qmul invD (naturalPoint d) ≐ qone :=
    (qmul_commutative invD (naturalPoint d)).eqTrans (qmul_naturalPoint_ofGaussian_oneCode hd)
  have p5 := matScale_congr hMul (same_refl (matId N) N N)
  have p6 := matScale_one (Γ := Γ) (matId N) N N (matId_canonical N)
  exact chain hMain (chain p4 (chain p5 p6))

theorem tower_lattice_det_nonzero (s e : PTm n) :
    let N := two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    Γ ⊢[PRAAx] neg (scalarDet (towerLattice s e) N ≐ qzero) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_det_nonzero_of_scaled_inv hEx.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂

theorem tower_lattice_automorphism_det_norm_one (s e U : PTm n)
    (hAuto : Γ ⊢[PRAAx] same (pull (towerLattice s e) U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let N := two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    Γ ⊢[PRAAx] qmul (point (scalarDet U N)) (scalarDet U N) ≐ qone :=
  coded_automorphism_det_norm_one _ U _ hAuto (tower_lattice_det_nonzero s e)

theorem tower_lattice_automorphism_left_inverse (s e U : PTm n)
    (hAuto : Γ ⊢[PRAAx] same (pull (towerLattice s e) U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    let d := num 9239 * q
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let U_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint U N N) N N N) K N N N) N N
    Γ ⊢[PRAAx] same (rightMap U_L U N N N) (matId N) N N := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_isometry_explicit_left_inverse hEx.andE₁ hAuto hEx.andE₂.andE₂.andE₂.andE₂.andE₂

private theorem scaled_const_box_of_tower_ineq {s e a scale : PTm n}
    (hScale : Γ ⊢[PRAAx] le one scale)
    (hProd : Γ ⊢[PRAAx]
      le (num 9239 * (num 18480 * (num 3 * pw (num 3) e * pw two s)) * (a * a))
        (num 147840 * (num 4620 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) *
          (scale * scale))) :
    Γ ⊢[PRAAx] lt a (num 124 * scale) := by
  let M := num 3 * pw (num 3) e * pw two s
  let q := num 18480 * M
  have hM : Γ ⊢[PRAAx] le one M :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) (one_le_pw (by ipra_le!) e))
      (one_le_pw (by ipra_le!) s)
  have hC : Γ ⊢[PRAAx] le one q := Common.one_le_mul _ _ (by ipra_le!) hM
  have hPhi : Γ ⊢[PRAAx] phi q ≐ num 3840 * M := tower_totient s e
  have hLHS : Γ ⊢[PRAAx] num 9239 * q * (a * a) ≐ q * (num 9239 * (a * a)) := by ipra_ring
  have hRHS1 : Γ ⊢[PRAAx]
      num 147840 * (num 4620 * phi q) * (scale * scale) ≐
        num 147840 * (num 4620 * (num 3840 * M)) * (scale * scale) :=
    congrMul (congrMul (.eqRefl (num 147840)) (congrMul (.eqRefl (num 4620)) hPhi)) (.eqRefl _)
  have hRHS2 : Γ ⊢[PRAAx]
      num 147840 * (num 4620 * (num 3840 * M)) * (scale * scale) ≐
        q * (num 141926400 * (scale * scale)) := by
    unfold q M; ipra_ring
  have hCanceled : Γ ⊢[PRAAx] le (num 9239 * (a * a)) (num 141926400 * (scale * scale)) :=
    Common.mul_cancel_le hC (le_congr hLHS (hRHS1.eqTrans hRHS2) hProd)
  refine .orE (lt_or_le a (num 124 * scale)) Prf.hyp0 ?_
  have hSq : (le (num 124 * scale) a :: Γ) ⊢[PRAAx]
      le (num 142058864 * (scale * scale)) (num 9239 * (a * a)) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_left (num 9239) (Common.mul_le_mul Prf.hyp0 Prf.hyp0))
  have hScaleSq : Γ ⊢[PRAAx] le one (scale * scale) := Common.one_le_mul _ _ hScale hScale
  have hMulLe : (le (num 124 * scale) a :: Γ) ⊢[PRAAx]
      le ((scale * scale) * num 142058864) ((scale * scale) * num 141926400) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_trans hSq hCanceled.wk)
  have hContra := Common.mul_cancel_le hScaleSq.wk hMulLe
  have hLt : Γ ⊢[PRAAx] lt (num 141926400) (num 142058864) := Foundations.NumeralPrimes.num_lt (by norm_num)
  exact .botE _ (lt_irrefl (num 141926400) _ (lt_of_lt_of_le hLt.wk hContra))

theorem tower_lattice_automorphism_const_bound (s e U i j : PTm n)
    (hUcan : Γ ⊢[PRAAx] canonicalCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntU : Γ ⊢[PRAAx] SpreadCodedKroneckerDeterminant.integerCells U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx] same (pull (towerLattice s e) U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf (fstT (cell U i j)))) (num 123) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let a := zabs (numeratorOf (fstT (cell U i j)))
  have hBox := tower_lattice_integer_automorphism_box s e U i j hUcan hIntU hAuto hi hj
  have hABnd := tower_lattice_inv_diag_bound s e i hi
  have hKBnd := tower_lattice_diag_bound s e j hj
  have hProd := le_trans hBox.andE₂.andE₂ (Common.mul_le_mul hABnd.andE₂.andE₂ hKBnd.andE₂.andE₂)
  have hLt := scaled_const_box_of_tower_ineq (s := s) (e := e) (a := a) (scale := one)
    (le_refl one) (le_congr (.eqRefl _) (by ipra_ring) hProd)
  exact Order.le_of_lt_succ (lt_congr (.eqRefl _) (by ipra_ring) hLt)

end UniformConstantBox

/-! ## Section 3: Split-Neighbor Diagonal Caps and Explicit Search Boxes -/

section SplitNeighborBoxes

theorem positive_qsub_naturalPoint_mul_invSq {p a : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * a))
        (qmul (ofGaussian oneCode p) (qmul (naturalPoint a) (ofGaussian oneCode p)))) := by
  have hp2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ hp hp
  have hScale : Γ ⊢[PRAAx]
      qmul (naturalPoint (p * p))
        (qsub (naturalPoint (p * p * a))
          (qmul (ofGaussian oneCode p) (qmul (naturalPoint a) (ofGaussian oneCode p)))) ≐
      qsub (naturalPoint (p * p * (p * p * a))) (naturalPoint a) := by
    have hMulInv : Γ ⊢[PRAAx] qmul (naturalPoint p) (ofGaussian oneCode p) ≐ qone :=
      qmul_naturalPoint_ofGaussian_oneCode hp
    have hInvSq : Γ ⊢[PRAAx]
        qmul (naturalPoint (p * p))
          (qmul (ofGaussian oneCode p) (qmul (naturalPoint a) (ofGaussian oneCode p))) ≐
        naturalPoint a := by
      have hDist : Γ ⊢[PRAAx]
          qmul (naturalPoint (p * p))
            (qmul (ofGaussian oneCode p) (qmul (naturalPoint a) (ofGaussian oneCode p))) ≐
          qmul (qmul (qmul (naturalPoint p) (ofGaussian oneCode p))
              (qmul (naturalPoint p) (ofGaussian oneCode p)))
            (naturalPoint a) := by
        refine Prf.eqTrans (qmul_congr (natural_point_mul p p).eqSymm (.eqRefl _)) ?_
        ipra_gauss_eq
      refine hDist.eqTrans ((qmul_congr (qmul_congr hMulInv hMulInv) (.eqRefl _)).eqTrans ?_)
      exact (qmul_congr (qmul_one_right qone qone_canonical) (.eqRefl _)).eqTrans
        ((qmul_commutative qone _).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))))
    have hDistSub : Γ ⊢[PRAAx]
        qmul (naturalPoint (p * p))
          (qsub (naturalPoint (p * p * a))
            (qmul (ofGaussian oneCode p) (qmul (naturalPoint a) (ofGaussian oneCode p)))) ≐
        qsub (qmul (naturalPoint (p * p)) (naturalPoint (p * p * a)))
          (qmul (naturalPoint (p * p))
            (qmul (ofGaussian oneCode p) (qmul (naturalPoint a) (ofGaussian oneCode p)))) := by
      ipra_gauss_eq
    exact hDistSub.eqTrans (qsub_congr (natural_point_mul _ _) hInvSq)
  have hLe : Γ ⊢[PRAAx] le a (p * p * (p * p * a)) :=
    le_congr (one_mul a) (by ipra_ring) (mul_le_mul_right a (Common.one_le_mul _ _ hp2 hp2))
  exact positive_cancel_natural hp2 (qsub_canonical _ _)
    (positive_congr hScale.eqSymm (positive_qsub_naturalPoint_of_le hLe))

private theorem split_neighbor_diag_upper_core {G B a0 b0 p k N j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagEq : Γ ⊢[PRAAx] cell G j j ≐ naturalPoint (natVal (cell G j j)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell G j j)) B)
    (ha0 : Γ ⊢[PRAAx] point a0 ≐ a0)
    (hb0 : Γ ⊢[PRAAx] point b0 ≐ b0)
    (hBranchA : Γ ⊢[PRAAx]
      (qmul a0 (qmul (naturalPoint (natVal (cell G j j))) a0) ≐
          naturalPoint (p * p * natVal (cell G j j))) ⋎
      (qmul a0 (qmul (naturalPoint (natVal (cell G j j))) a0) ≐
          qmul (ofGaussian oneCode p) (qmul (naturalPoint (natVal (cell G j j))) (ofGaussian oneCode p))))
    (hBranchB : Γ ⊢[PRAAx]
      (qmul b0 (qmul (naturalPoint (natVal (cell G j j))) b0) ≐
          naturalPoint (p * p * natVal (cell G j j))) ⋎
      (qmul b0 (qmul (naturalPoint (natVal (cell G j j))) b0) ≐
          qmul (ofGaussian oneCode p) (qmul (naturalPoint (natVal (cell G j j))) (ofGaussian oneCode p))))
    (hPosA : Γ ⊢[PRAAx] positive a0) (hPosB : Γ ⊢[PRAAx] positive b0) :
    let G' := pull G (diagSplit a0 b0 qone k N) N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B)) (cell G' j j)) ⋏
      canonical (cell G' j j) ⋏
      positive (cell G' j j) := by
  intro G'
  let nVal := natVal (cell G j j)
  have hp2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ hp hp
  have hLeB : Γ ⊢[PRAAx] le (p * p * nVal) (p * p * B) := mul_le_mul_left (p * p) hDiagLe
  have hBranchPos : ∀ {u : PTm n},
      (Γ ⊢[PRAAx]
        (u ≐ naturalPoint (p * p * nVal)) ⋎
        (u ≐ qmul (ofGaussian oneCode p) (qmul (naturalPoint nVal) (ofGaussian oneCode p)))) →
      (Γ ⊢[PRAAx] positive (qsub (naturalPoint (p * p * B)) u)) := by
    intro u hU
    refine .orE hU ?_ ?_
    · exact positive_congr (qsub_congr (.eqRefl _) Prf.hyp0.eqSymm)
        (positive_qsub_naturalPoint_of_le hLeB.wk)
    · have hSum : ((u ≐ qmul (ofGaussian oneCode p) (qmul (naturalPoint nVal) (ofGaussian oneCode p))) :: Γ) ⊢[PRAAx]
          positive (qadd (qsub (naturalPoint (p * p * B)) (naturalPoint (p * p * nVal)))
            (qsub (naturalPoint (p * p * nVal))
              (qmul (ofGaussian oneCode p) (qmul (naturalPoint nVal) (ofGaussian oneCode p))))) :=
        positive_add _ _ (positive_qsub_naturalPoint_of_le hLeB.wk)
          (positive_qsub_naturalPoint_mul_invSq hp.wk)
      have hSubEq : ((u ≐ qmul (ofGaussian oneCode p) (qmul (naturalPoint nVal) (ofGaussian oneCode p))) :: Γ) ⊢[PRAAx]
          qadd (qsub (naturalPoint (p * p * B)) (naturalPoint (p * p * nVal)))
            (qsub (naturalPoint (p * p * nVal))
              (qmul (ofGaussian oneCode p) (qmul (naturalPoint nVal) (ofGaussian oneCode p)))) ≐
          qsub (naturalPoint (p * p * B)) u :=
        (by ipra_gauss_eq : _ ⊢[PRAAx]
          qadd (qsub (naturalPoint (p * p * B)) (naturalPoint (p * p * nVal)))
            (qsub (naturalPoint (p * p * nVal))
              (qmul (ofGaussian oneCode p) (qmul (naturalPoint nVal) (ofGaussian oneCode p)))) ≐
          qsub (naturalPoint (p * p * B))
            (qmul (ofGaussian oneCode p) (qmul (naturalPoint nVal) (ofGaussian oneCode p)))).eqTrans
          (qsub_congr (.eqRefl _) Prf.hyp0.eqSymm)
      exact positive_congr hSubEq hSum
  have hCell := (pull_diagSplit_at (k := k) ha0 hb0 point_one hj hj).eqTrans
    (qmul_congr (.eqRefl _) (qmul_congr hDiagEq (.eqRefl _)))
  have hCap : Γ ⊢[PRAAx] positive (qsub (naturalPoint (p * p * B)) (cell G' j j)) := by
    refine .orE (lt_or_le j k) ?_ ?_
    · have hEq : (lt j k :: Γ) ⊢[PRAAx] cell G' j j ≐ qmul a0 (qmul (naturalPoint nVal) a0) :=
        hCell.wk.eqTrans (qmul_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)
          (qmul_congr (.eqRefl _) (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)))
      exact positive_congr (qsub_congr (.eqRefl _) hEq.eqSymm) (hBranchPos hBranchA).wk
    · refine .orE (lt_or_le j (k + k)) ?_ ?_
      · have hEq : (lt j (k + k) :: le k j :: Γ) ⊢[PRAAx]
            cell G' j j ≐ qmul b0 (qmul (naturalPoint nVal) b0) :=
          hCell.wk.wk.eqTrans (qmul_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)
            (qmul_congr (.eqRefl _) (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
        exact positive_congr (qsub_congr (.eqRefl _) hEq.eqSymm) (hBranchPos hBranchB).wk.wk
      · have hEq : (le (k + k) j :: le k j :: Γ) ⊢[PRAAx] cell G' j j ≐ naturalPoint nVal :=
          hCell.wk.wk.eqTrans
            ((qmul_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)
              (qmul_congr (.eqRefl _) (splitDiagVal_tail _ _ _ _ _ Prf.hyp0))).eqTrans
              ((qmul_congr (.eqRefl _) (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one)))).eqTrans
                ((qmul_commutative _ _).eqTrans
                  (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))))))
        have hLeTail : Γ ⊢[PRAAx] le nVal (p * p * B) :=
          le_trans hDiagLe (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B hp2))
        exact positive_congr (qsub_congr (.eqRefl _) hEq.eqSymm)
          (positive_qsub_naturalPoint_of_le hLeTail.wk.wk)
  have hCan : Γ ⊢[PRAAx] canonical (cell G' j j) :=
    canonical_congr hCell (qmul_canonical _ _)
  have hPos : Γ ⊢[PRAAx] positive (cell G' j j) := by
    refine .orE (lt_or_le j k) ?_ ?_
    · have hEq : (lt j k :: Γ) ⊢[PRAAx] cell G' j j ≐ qmul a0 (qmul (naturalPoint nVal) a0) :=
        hCell.wk.eqTrans (qmul_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)
          (qmul_congr (.eqRefl _) (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)))
      exact positive_congr hEq.eqSymm
        (positive_multiply _ _ hPosA.wk (positive_multiply _ _ (positive_naturalPoint _) hPosA.wk))
    · refine .orE (lt_or_le j (k + k)) ?_ ?_
      · have hEq : (lt j (k + k) :: le k j :: Γ) ⊢[PRAAx]
            cell G' j j ≐ qmul b0 (qmul (naturalPoint nVal) b0) :=
          hCell.wk.wk.eqTrans (qmul_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)
            (qmul_congr (.eqRefl _) (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
        exact positive_congr hEq.eqSymm
          (positive_multiply _ _ hPosB.wk.wk
            (positive_multiply _ _ (positive_naturalPoint _) hPosB.wk.wk))
      · have hEq : (le (k + k) j :: le k j :: Γ) ⊢[PRAAx] cell G' j j ≐ naturalPoint nVal :=
          hCell.wk.wk.eqTrans
            ((qmul_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)
              (qmul_congr (.eqRefl _) (splitDiagVal_tail _ _ _ _ _ Prf.hyp0))).eqTrans
              ((qmul_congr (.eqRefl _) (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one)))).eqTrans
                ((qmul_commutative _ _).eqTrans
                  (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))))))
        exact positive_congr hEq.eqSymm (positive_naturalPoint _)
  exact .andI hCap (.andI hCan hPos)

private theorem split_mul_p_branch {p x : PTm n} :
    Γ ⊢[PRAAx] qmul (naturalPoint p) (qmul (naturalPoint x) (naturalPoint p)) ≐
      naturalPoint (p * p * x) :=
  (qmul_congr (.eqRefl _) (natural_point_mul x p)).eqTrans
    ((natural_point_mul p (x * p)).eqTrans (natural_congr (by ipra_ring)))

theorem split_neighbor_diag_upper_S {G B p k N j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagEq : Γ ⊢[PRAAx] cell G j j ≐ naturalPoint (natVal (cell G j j)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell G j j)) B) :
    let S := diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N
    let G' := pull G S N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B)) (cell G' j j)) ⋏
      canonical (cell G' j j) ⋏
      positive (cell G' j j) :=
  split_neighbor_diag_upper_core hp hj hDiagEq hDiagLe
    (point_naturalPoint p) (point_ofGaussian_oneCode hp)
    (.orI₁ split_mul_p_branch) (.orI₂ (.eqRefl _))
    (positive_naturalPoint p) (positive_ofGaussian_oneCode hp)

theorem split_neighbor_diag_upper_Sinv {G B p k N j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagEq : Γ ⊢[PRAAx] cell G j j ≐ naturalPoint (natVal (cell G j j)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell G j j)) B) :
    let Sinv := diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N
    let G' := pull G Sinv N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B)) (cell G' j j)) ⋏
      canonical (cell G' j j) ⋏
      positive (cell G' j j) :=
  split_neighbor_diag_upper_core hp hj hDiagEq hDiagLe
    (point_ofGaussian_oneCode hp) (point_naturalPoint p)
    (.orI₂ (.eqRefl _)) (.orI₁ split_mul_p_branch)
    (positive_ofGaussian_oneCode hp) (positive_naturalPoint p)

theorem int_box_of_diag_caps {Ba Bg d a g x : PTm n}
    (hIntX : Γ ⊢[PRAAx] SpreadCodedKroneckerDeterminant.isIntCell x)
    (hPa : Γ ⊢[PRAAx] positive a)
    (hBa : Γ ⊢[PRAAx] positive (qsub (naturalPoint Ba) a))
    (hBg : Γ ⊢[PRAAx] positive (qsub (naturalPoint Bg) g))
    (hBound : Γ ⊢[PRAAx] positive (qsub (qmul a g) (qmul (naturalPoint d) (qmul (point x) x)))) :
    Γ ⊢[PRAAx] le (d * (zabs (numeratorOf (fstT x)) * zabs (numeratorOf (fstT x)))) (Ba * Bg) := by
  have hSum : Γ ⊢[PRAAx]
      positive (qadd (qadd (qmul (qsub (naturalPoint Ba) a) (naturalPoint Bg))
          (qmul a (qsub (naturalPoint Bg) g)))
        (qsub (qmul a g) (qmul (naturalPoint d) (qmul (point x) x)))) :=
    positive_add _ _
      (positive_add _ _ (positive_multiply _ _ hBa (positive_naturalPoint Bg))
        (positive_multiply _ _ hPa hBg))
      hBound
  have hAlg : Γ ⊢[PRAAx]
      qadd (qadd (qmul (qsub (naturalPoint Ba) a) (naturalPoint Bg))
          (qmul a (qsub (naturalPoint Bg) g)))
        (qsub (qmul a g) (qmul (naturalPoint d) (qmul (point x) x))) ≐
      qsub (naturalPoint (Ba * Bg)) (qmul (naturalPoint d) (qmul (point x) x)) :=
    (by ipra_gauss_eq : Γ ⊢[PRAAx]
      qadd (qadd (qmul (qsub (naturalPoint Ba) a) (naturalPoint Bg))
          (qmul a (qsub (naturalPoint Bg) g)))
        (qsub (qmul a g) (qmul (naturalPoint d) (qmul (point x) x))) ≐
      qsub (qmul (naturalPoint Ba) (naturalPoint Bg)) (qmul (naturalPoint d) (qmul (point x) x))).eqTrans
      (qsub_congr (natural_point_mul Ba Bg) (.eqRefl _))
  exact int_box_of_positive_sub hIntX (positive_congr hAlg hSum)

theorem tower_to_split_neighbor_integer_box (s e p k X i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntX : Γ ⊢[PRAAx] SpreadCodedKroneckerDeterminant.integerCells X
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx]
      same
        (pull (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (pull (towerLattice s e)
          (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    Γ ⊢[PRAAx] lt (zabs (numeratorOf (fstT (cell X i j)))) (num 124 * p) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let N := two * phi q
  let S := diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N
  let G' := pull (towerLattice s e) S N
  have hBound := tower_lattice_isometry_bound s e X G' i j hXcan hIso hi hj
  have hABnd := tower_lattice_inv_diag_bound s e i hi
  have hKBnd := tower_lattice_diag_bound s e j hj
  have hGBnd := split_neighbor_diag_upper_S (k := k) hp hj hKBnd.andE₁ hKBnd.andE₂.andE₂
  have hPa : Γ ⊢[PRAAx] positive (cell (towerLatticeInv s e) i i) :=
    positive_congr hABnd.andE₁.eqSymm (positive_naturalPoint _)
  have hBox := int_box_of_diag_caps
    (SpreadCodedKroneckerDeterminant.integerCells_at hIntX hi hj)
    hPa hABnd.andE₂.andE₁ hGBnd.andE₁ hBound
  exact scaled_const_box_of_tower_ineq hp
    (le_congr (.eqRefl _) (by ipra_ring) hBox)

theorem split_neighbor_to_tower_integer_box (s e p k X i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntX : Γ ⊢[PRAAx] SpreadCodedKroneckerDeterminant.integerCells X
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx]
      same
        (pull
          (pull (towerLattice s e)
            (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (towerLattice s e)
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    Γ ⊢[PRAAx] lt (zabs (numeratorOf (fstT (cell X i j)))) (num 124 * p) := by
  have hBound := tower_split_neighbor_isometry_bound s e p k X (towerLattice s e) i j hp hXcan hIso hi hj
  have hABnd := tower_lattice_inv_diag_bound s e i hi
  have hKBnd := tower_lattice_diag_bound s e j hj
  have hA'Bnd := split_neighbor_diag_upper_Sinv (k := k) hp hi hABnd.andE₁ hABnd.andE₂.andE₂
  have hBox := int_box_of_diag_caps
    (SpreadCodedKroneckerDeterminant.integerCells_at hIntX hi hj)
    hA'Bnd.andE₂.andE₂ hA'Bnd.andE₁ hKBnd.andE₂.andE₁ hBound
  exact scaled_const_box_of_tower_ineq hp
    (le_congr (.eqRefl _) (by ipra_ring) hBox)

theorem split_neighbor_automorphism_integer_box (s e p k U i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hUcan : Γ ⊢[PRAAx] canonicalCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntU : Γ ⊢[PRAAx] SpreadCodedKroneckerDeterminant.integerCells U
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx]
      same
        (pull
          (pull (towerLattice s e)
            (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (pull (towerLattice s e)
          (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    Γ ⊢[PRAAx] lt (zabs (numeratorOf (fstT (cell U i j)))) (num 124 * (p * p)) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let N := two * phi q
  let S := diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N
  let G' := pull (towerLattice s e) S N
  have hBound := tower_split_neighbor_isometry_bound s e p k U G' i j hp hUcan hAuto hi hj
  have hABnd := tower_lattice_inv_diag_bound s e i hi
  have hKBnd := tower_lattice_diag_bound s e j hj
  have hA'Bnd := split_neighbor_diag_upper_Sinv (k := k) hp hi hABnd.andE₁ hABnd.andE₂.andE₂
  have hG'Bnd := split_neighbor_diag_upper_S (k := k) hp hj hKBnd.andE₁ hKBnd.andE₂.andE₂
  have hBox := int_box_of_diag_caps
    (SpreadCodedKroneckerDeterminant.integerCells_at hIntU hi hj)
    hA'Bnd.andE₂.andE₂ hA'Bnd.andE₁ hG'Bnd.andE₁ hBound
  exact scaled_const_box_of_tower_ineq (Common.one_le_mul _ _ hp hp)
    (le_congr (.eqRefl _) (by ipra_ring) hBox)

theorem tower_split_neighbor_det_nonzero (s e p k : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    let G' := pull (towerLattice s e)
      (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N
    Γ ⊢[PRAAx] neg (scalarDet G' N ≐ qzero) := by
  intro q N G'
  have hDetEq := coded_split_neighbor_det p k (towerLattice s e) N hp hk
  have hNz := tower_lattice_det_nonzero (Γ := Γ) s e
  exact .impI (.impE hNz.wk (hDetEq.wk.eqSymm.eqTrans Prf.hyp0))

theorem tower_split_neighbor_automorphism_det_norm_one (s e p k U : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx]
      same
        (pull
          (pull (towerLattice s e)
            (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (pull (towerLattice s e)
          (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let N := two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    Γ ⊢[PRAAx] qmul (point (scalarDet U N)) (scalarDet U N) ≐ qone :=
  coded_automorphism_det_norm_one _ U _ hAuto (tower_split_neighbor_det_nonzero s e p k hp hk)

end SplitNeighborBoxes

#print axioms iterForm_diag
#print axioms iterInv_diag
#print axioms tower_lattice_diag_bound
#print axioms tower_lattice_inv_diag_bound
#print axioms coded_det_nonzero_of_scaled_inv
#print axioms coded_isometry_explicit_left_inverse
#print axioms tower_lattice_automorphism_det_norm_one
#print axioms tower_lattice_automorphism_const_bound
#print axioms tower_to_split_neighbor_integer_box
#print axioms split_neighbor_to_tower_integer_box
#print axioms split_neighbor_automorphism_integer_box
#print axioms tower_split_neighbor_automorphism_det_norm_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerBoxes
