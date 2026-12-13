import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedTraceFamily

/-!
# Variable-Rank Adapted Split Neighbors, Trace Family, and Tower Search Boxes

Lifts the fixed-rank `Algebra/AdaptedNeighbor.lean` adaptation (`H = G[U]`, `G' = H[S] = G[U S]`)
to variable rank `N` on coded Gaussian-rational matrices with only `G` and `U, V` (`V U = c I`):
1. Global entrywise integrality (`isIntCell_point`, `integerCells_adjoint`, `integerCells_rightMap`,
   `integerCells_pull`, `isIntCell_of_mul_pow_isIntCell_and_qIntegral`,
   `adapted_split_neighbor_integerCells`).
2. Adapted split-neighbor inverse (`adaptedSplitInv`), two-sided basis identities, definiteness,
   isometry bounds, determinant preservation (`adapted_split_neighbor_det_eq`,
   `adapted_split_neighbor_det_nonzero`, `adapted_split_neighbor_automorphism_det_norm_one`),
   and discriminant coprimality (`adapted_split_neighbor_discriminant_coprime`).
3. Adapted `𝒪_K`-structure operator `adaptedOmega`, quadratic relation `adaptedOmega_quadratic`,
   trace-partner identity `adaptedTracePartner_eq_rightMap`, and CM Hermitian classification for both
   adapted-to-base isometries and adapted split-neighbor automorphisms.
4. Explicit adapted diagonal caps and finite polynomial-in-`(p, B_H, B_AU)` integer search boxes.
5. Tower specializations removing the conductor factor `q` via `tower_totient` (`9239 |X_ij|^2 ≤ 30720 p^2 B_H`
   and `c^2 ⋅ 9239 |X_ij|^2 ≤ 960 p^2 B_AU`).
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedAdaptedNeighbor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat subst_zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' eq_of_dvd' dvd_trans' dvd_mul' gcd_greatest')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime lpf lpf_dvd lpf_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open ComplexLogarithmRemainder
  (code re im scale oneCode mul eval_re_code eval_im_code)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_add positive_multiply)
open GaussianRationalConjugation
  (point point_congr point_one point_zero point_canonical point_embed subst_point)
open GaussianRationalHorner
  (qzero qadd qmul canonical canonical_congr canonical_unique represents represents_congr
   ofGaussian ofGaussian_canonical ofGaussian_represents qmul_canonical qmul_represents
   subst_qzero subst_qadd subst_qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMetric (qsub qsub_canonical qnegative subst_qsub subst_qnegative)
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
  (equal equal_of_values equal_refl re_mul im_mul re_scale im_scale re_one im_one)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianTranslatedNonconstant (recode recode_eq)
open RationalGaussianEmbedding
  (embed scalarZero native embed_canonical embed_represents embed_from_representation
   scalar_zero_represents subst_embed)
open RationalNormalForm
  (wellFormed denominator_positive positive_integer_cancel well_formed_unique
   normalize_well_formed normalize_fixed_point)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_zero signed_one signed_mul)
open SpreadCodedCyclotomicGramInverse
  (ordinaryCycForm towerAlpha towerBeta towerLattice iterModulus
   ordinary_tower_discriminant_coprime_of_room)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedKroneckerDeterminant
  (isIntCell integerCells integerCells_at isIntCell_congr isIntCell_signed eq_signed_of_isIntCell
   isIntCell_natural isIntCell_qzero isIntCell_qone isIntCell_qmul integerCells_matrixProduct
   detPos detNeg detDisc scalarDet_integer scalarDet_nonneg_signed positive_scalarDet_gram
   subst_isIntCell subst_integerCells)
open SpreadCodedLatticeGeometry
  (diagSplit diagSplit_at diagSplit_canonical splitDiagEntry splitDiagEntry_eq splitDiagEntry_ne
   splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail splitNeighborForm coded_split_neighbor
   subst_diagSplit)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId canonicalCells canonical_at canonical_of_same
   canonical_of_self_adjoint same_refl rightMap_canonical adjoint_canonical matScale_canonical
   matId_canonical matAdd_congr matScale_congr matScale_mul matScale_one matScale_at matId_at
   adjoint_id adjoint_scale rightMap_id_left rightMap_id_right rightMap_add_left
   rightMap_add_right rightMap_scale_left rightMap_scale_right subst_matScale subst_matId
   subst_canonicalCells)
open SpreadCodedPAdicIntegrality
  (qIntegral matIntegral subst_qIntegral subst_matIntegral)
open SpreadCodedShellBounds
  (natVal diagSplit_self_adjoint diagSplit_mul_inv coded_gram_inv_definite
   coded_isometry_entry_bound_of_gram_inv tower_lattice_inverse_pair_exact
   tower_lattice_isometry_bound)
open SpreadCodedSplitNeighborDeterminant
  (scalarDet_of_same detDisc_of_scalarDet_eq scalarDet_rightMap scalarDet_pull
   coded_isometry_refl coded_split_neighbor_det tower_lattice_self_adjoint)
open SpreadCodedTowerBoxes
  (one_le_pw positive_naturalPoint naturalPoint_inj scalarDet_matScale_id
   coded_det_nonzero_of_scaled_inv coded_automorphism_det_norm_one_of_scaled_inv
   tower_lattice_diag_bound tower_lattice_inv_diag_bound split_neighbor_diag_upper_S
   split_neighbor_diag_upper_Sinv int_box_of_diag_caps)
open SpreadCodedTowerHenselSeed
  (towerLatticeInv rightMap_same_matrixProduct qmul_naturalPoint_ofGaussian_oneCode
   point_naturalPoint point_ofGaussian_oneCode)
open SpreadCodedTraceFamily
  (left_inverse_is_right_inverse coded_isometry_two_sided_inverse coded_isometry_reverse
   coded_commute_of_two_forms_general tower_commute_of_two_forms matZero matZero_canonical
   omegaMat omegaMat_canonical omegaMat_quadratic codedRealify unrealify0 unrealify1
   okPull0 okPull1 codedTraceForm codedTraceForm_canonical coded_trace_family_of_hermitian_isometry
   coded_cm_hermitian_of_trace_family tower_lattice_eq_codedTraceForm
   tower_cm_hermitian_of_trace_family)
open SpreadMatrixTrace
  (same row read chain flip pre post assoc star reverse_product subst_same)
open SpreadNeighborDeterminantDivisor (signed_balance)
open SpreadNeighborOrdinaryConductor
  (bases exponents conductor tower_conductor power_product tower_totient subst_conductor)
open SpreadNeighborPullAdjoint (double_adjoint_at self_adjoint_pull self_adjoint_of_pull)
open SpreadNeighborTraceForm (pull compose subst_pull)
open SpreadOrthogonalProjector (adjoint gram adjoint_at subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Global Matrix Integrality and Local-to-Global Denominator Descent -/

section GlobalIntegrality

private theorem natural_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

private theorem natural_signed (a : PTm n) : Γ ⊢[PRAAx] naturalPoint a ≐ signed a zero := by
  ipra_induct a using [subst_naturalPoint, SourceCoefficientReductionSignedScalar.subst_signed]
  · exact natural_point_zero.eqTrans signed_zero.eqSymm
  · ipra_step [ih] using [subst_naturalPoint, SourceCoefficientReductionSignedScalar.subst_signed]
    ipra_rw [succ_eq_add_one (var 0 : PTm (n + 1))]
      using [SourceCoefficientReductionSignedScalar.subst_signed, subst_naturalPoint]
    exact (natural_point_add (var 0) one).eqSymm.eqTrans
      ((qadd_congr ih (natural_point_one.eqTrans signed_one.eqSymm)).eqTrans
        ((SourceCoefficientReductionSignedScalar.signed_add _ _ _ _).eqTrans
          (signed_congr (by ipra_ring))))

private theorem integerCells_congr_same {A B m : PTm n}
    (hSame : Γ ⊢[PRAAx] same A B m m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells A m := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] with [hSame, hB] using [subst_same, subst_integerCells, subst_cell]
  exact isIntCell_congr (read hSame hi hj).eqSymm (integerCells_at hB hi hj)

private theorem adjoint_adjoint_canonical {X M N : PTm n}
    (hX : Γ ⊢[PRAAx] canonicalCells X M N) :
    Γ ⊢[PRAAx] same (adjoint (adjoint X M N) N M) X M N := by
  unfold same row
  ipra_enter [hi, hj] with [hX] using [subst_adjoint, subst_canonicalCells]
  exact (double_adjoint_at _ _ _ _ _ hi hj).eqTrans (recode_eq _ (canonical_at hX hi hj))

private theorem isIntCell_represents_native {q : PTm n}
    (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] represents q (native (numeratorOf (fstT q))) one :=
  represents_congr hq.andE₂.eqSymm (equal_refl _) hq.andE₁ (embed_represents (fstT q))

private theorem isIntCell_scalarDet {A m : PTm n}
    (hA : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] isIntCell (scalarDet A m) :=
  isIntCell_congr (scalarDet_integer hA).eqSymm (isIntCell_signed _ _)

private theorem isIntCell_mul_eq_naturalPoint {q r m : PTm n}
    (hq : Γ ⊢[PRAAx] isIntCell q)
    (hr : Γ ⊢[PRAAx] isIntCell r)
    (hm : Γ ⊢[PRAAx] qmul q r ≐ naturalPoint m) :
    Γ ⊢[PRAAx] zabs (numeratorOf (fstT q)) * zabs (numeratorOf (fstT r)) ≐ m := by
  let a := numeratorOf (fstT q)
  let b := numeratorOf (fstT r)
  let E := denominatorOf (fstT (qmul q r))
  have hE : Γ ⊢[PRAAx] le one E := denominator_positive _
  have hProd := qmul_represents q r (native a) (native b) one one
    (le_refl one) (le_refl one) (isIntCell_represents_native hq) (isIntCell_represents_native hr)
  have hNat := represents_congr hm.eqSymm (equal_refl _) (.eqRefl one) (natural_point_represents m)
  have hCmp : Γ ⊢[PRAAx] ZT.eq (a * b * ZT.ofNat E) (ZT.ofNat m * ZT.ofNat E) := by
    have eP := ZT.toZ_eq hProd.andE₁
    have eN := ZT.toZ_eq hNat.andE₁
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one, mul_one, Q.mk_mul,
      re_mul, re_scale, re_one, native, eval_re_code, eval_im_code,
      Q.mk_zero, map_zero] at eP eN ⊢
    linear_combination eP - eN
  have hZ := positive_integer_cancel E (a * b) (ZT.ofNat m) hE hCmp
  exact ((Foundations.GapDecision.zabs_mul a b).eqSymm.eqTrans
    (zabs_congr (ZT.toZ_eq hZ))).eqTrans (zabs_ofNat m)

private theorem isIntCell_sq {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] qmul q q ≐
      naturalPoint (zabs (numeratorOf (fstT q)) * zabs (numeratorOf (fstT q))) := by
  let a := numeratorOf (fstT q)
  have hSqZ : Γ ⊢[PRAAx] ZT.eq (a * a) (ZT.ofNat (zabs a * zabs a)) := by
    refine .orE (le_total a.neg a.pos) ?_ ?_
    · have hp := eq_add_of_le (Prf.hyp0 : (le a.neg a.pos :: Γ) ⊢[PRAAx] le a.neg a.pos)
      have hz : (le a.neg a.pos :: Γ) ⊢[PRAAx] zabs a ≐ monus a.pos a.neg :=
        (congrAdd (.eqRefl _) (Prf.hyp0 : _ ⊢[PRAAx] monus a.neg a.pos ≐ zero)).eqTrans (add_zero _)
      apply ZT.derive
      have e1 := natEq hp
      have e2 := natEq hz
      simp only [Q.mk_add, map_add] at e1
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      dsimp only [ZT.toZ]
      rw [e2, e1]
      ring
    · have hn := eq_add_of_le (Prf.hyp0 : (le a.pos a.neg :: Γ) ⊢[PRAAx] le a.pos a.neg)
      have hz : (le a.pos a.neg :: Γ) ⊢[PRAAx] zabs a ≐ monus a.neg a.pos :=
        (congrAdd (Prf.hyp0 : _ ⊢[PRAAx] monus a.pos a.neg ≐ zero) (.eqRefl _)).eqTrans (zero_add _)
      apply ZT.derive
      have e1 := natEq hn
      have e2 := natEq hz
      simp only [Q.mk_add, map_add] at e1
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      dsimp only [ZT.toZ]
      rw [e2, e1]
      ring
  have hProd := qmul_represents q q (native a) (native a) one one
    (le_refl one) (le_refl one) (isIntCell_represents_native hq) (isIntCell_represents_native hq)
  have hValEq : Γ ⊢[PRAAx] equal (mul (native a) (native a)) (scale (zabs a * zabs a) oneCode) := by
    apply equal_of_values
    · have ea := ZT.toZ_eq hSqZ
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at ea
      simp only [re_mul, re_scale, re_one, native, eval_re_code, eval_im_code,
        ZT.toZ_ofNat, Q.mk_mul, Q.mk_zero, map_mul, map_zero]
      linear_combination ea
    · simp only [im_mul, im_scale, im_one, native, eval_re_code, eval_im_code,
        ZT.toZ_ofNat, Q.mk_zero, map_zero]
      ring
  exact canonical_unique (qmul q q) (naturalPoint (zabs a * zabs a)) (scale (zabs a * zabs a) oneCode)
    one (qmul_canonical q q) (ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
    (represents_congr (.eqRefl _) hValEq (one_mul one) hProd) (natural_point_represents _)

theorem isIntCell_point {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] point q ≐ q :=
  (point_congr hq.andE₂).eqTrans ((point_embed (fstT q)).eqTrans hq.andE₂.eqSymm)

theorem integerCells_adjoint {A m : PTm n} (hA : Γ ⊢[PRAAx] integerCells A m) :
    Γ ⊢[PRAAx] integerCells (adjoint A m m) m := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] with [hA] using [subst_integerCells, subst_adjoint, subst_cell]
  have hc := integerCells_at hA hj hi
  exact isIntCell_congr ((isIntCell_point hc).eqSymm.eqTrans (adjoint_at _ _ _ _ _ hj hi).eqSymm) hc

theorem integerCells_rightMap {A B m : PTm n}
    (hA : Γ ⊢[PRAAx] integerCells A m) (hB : Γ ⊢[PRAAx] integerCells B m) :
    Γ ⊢[PRAAx] integerCells (rightMap A B m m m) m :=
  integerCells_congr_same (rightMap_same_matrixProduct A B m) (integerCells_matrixProduct hA hB)

theorem integerCells_pull {G X N : PTm n}
    (hG : Γ ⊢[PRAAx] integerCells G N) (hX : Γ ⊢[PRAAx] integerCells X N) :
    Γ ⊢[PRAAx] integerCells (pull G X N) N :=
  integerCells_rightMap (integerCells_adjoint hX) (integerCells_rightMap hG hX)

theorem prime_eq_of_dvd_prime {r p : PTm n}
    (hr : Γ ⊢[PRAAx] prime r) (hp : Γ ⊢[PRAAx] prime p) (hdvd : Γ ⊢[PRAAx] dvd r p) :
    Γ ⊢[PRAAx] r ≐ p := by
  have hrPos := Common.pos_of_two_le hr.andE₁
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hEq : Γ ⊢[PRAAx] p ≐ r * quo p r := eq_of_dvd' hrPos hdvd
  have hQuo1 : Γ ⊢[PRAAx] le one (quo p r) := by
    refine .orE (zero_or_succ (quo p r)) ?_ ?_
    · have hp0 : ((quo p r ≐ zero) :: Γ) ⊢[PRAAx] p ≐ zero :=
        hEq.wk.eqTrans ((congrMul (.eqRefl r) Prf.hyp0).eqTrans (mul_zero r))
      exact .botE _ (lt_irrefl zero _ (le_congr (.eqRefl one) hp0 (le_trans (le_succ_self one) hp2.wk)))
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)
  have hLe : Γ ⊢[PRAAx] le r p :=
    le_congr (Common.mul_one_right r) hEq.eqSymm (mul_le_mul_left r hQuo1)
  refine .orE (lt_or_le r p) ?_ (le_antisymm hLe.wk Prf.hyp0)
  have hAll : Γ ⊢[PRAAx]
      Fm.all (le two (var 0) ⟶ lt (var 0) (Syn.shift p) ⟶ neg (dvd (var 0) (Syn.shift p))) :=
    hp.andE₂
  have hAt : (lt r p :: Γ) ⊢[PRAAx] le two r ⟶ lt r p ⟶ neg (dvd r p) := by
    ipra_elim hAll.wk at r using [subst_ap2, subst_prime]
  exact .botE _ (.impE (.impE (.impE hAt hr.andE₁.wk) Prf.hyp0) hdvd.wk)

theorem prime_dvd_pw_local {r p e : PTm n}
    (hr : Γ ⊢[PRAAx] prime r) (h : Γ ⊢[PRAAx] dvd r (pw p e)) :
    Γ ⊢[PRAAx] dvd r p := by
  have hImp : Γ ⊢[PRAAx] dvd r (pw p e) ⟶ dvd r p := by
    ipra_induct e using [subst_ap2]
    · refine .impI ?_
      exact .botE _ (.impE (not_dvd_one hr.andE₁.wk) (dvd_congr (pw_zero p) Prf.hyp0))
    · ipra_step [ih] with [hr] using [subst_ap2, subst_prime]
      refine .impI ?_
      exact .orE
        (euclid_lemma_at hr.wk (dvd_congr (pw_succ (Syn.shift p) (var 0)) Prf.hyp0))
        (.impE ih.wk.wk Prf.hyp0) Prf.hyp0
  exact .impE hImp h

private theorem succ_succ_of_two_le {x : PTm n} (hx : Γ ⊢[PRAAx] le two x) :
    Γ ⊢[PRAAx] x ≐ succ (succ (monus x two)) :=
  (eq_add_of_le hx).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] two + monus x two ≐ (monus x two + one) + one).eqTrans
      ((congrAdd (succ_eq_add_one _).eqSymm (.eqRefl one)).eqTrans (succ_eq_add_one _).eqSymm))

theorem isIntCell_of_mul_pow_isIntCell_and_qIntegral {p e q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hCan : Γ ⊢[PRAAx] canonical q)
    (hInt : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint (pw p e)) q))
    (hLoc : Γ ⊢[PRAAx] qIntegral p q) :
    Γ ⊢[PRAAx] isIntCell q := by
  let x := fstT q
  let y := sndT q
  let m := pw p e
  let D₁ := denominatorOf x
  let D₂ := denominatorOf y
  let D := D₁ * D₂
  let r := qmul (naturalPoint m) q
  let u := numeratorOf (fstT r)
  let E₁ := denominatorOf (fstT r)
  let E₂ := denominatorOf (sndT r)
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hm : Γ ⊢[PRAAx] le one m := one_le_pw hp1 e
  have hD1 : Γ ⊢[PRAAx] le one D₁ := denominator_positive x
  have hD2 : Γ ⊢[PRAAx] le one D₂ := denominator_positive y
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hD1 hD2
  have hE2 : Γ ⊢[PRAAx] le one E₂ := denominator_positive (sndT r)
  have hRepQ : Γ ⊢[PRAAx]
      represents q (code (numeratorOf x * ZT.ofNat D₂) (numeratorOf y * ZT.ofNat D₁)) D := by
    refine .andI ?_ ?_ <;> apply ZT.derive <;>
      dsimp only [D, D₁, D₂, x, y] <;>
      simp only [eval_re_code, eval_im_code, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] <;> ring
  have hProd := qmul_represents (naturalPoint m) q (scale m oneCode) _ one D
    (le_refl one) hD (natural_point_represents m) hRepQ
  have hIntRep := isIntCell_represents_native hInt
  have hImCmp : Γ ⊢[PRAAx] ZT.eq (numeratorOf y * ZT.ofNat (m * D₁ * E₂))
      (ZT.ofNat zero * ZT.ofNat (m * D₁ * E₂)) := by
    have eP := ZT.toZ_eq hProd.andE₂
    have eN := ZT.toZ_eq hIntRep.andE₂
    apply ZT.derive
    dsimp only [E₂, r, D, D₁, D₂, x, y] at eP eN ⊢
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_one, Q.mk_zero, map_mul, map_one, map_zero,
      im_mul, re_scale, im_scale, re_one, im_one, eval_re_code, eval_im_code, native] at eP eN ⊢
    linear_combination eP - (Groth.ι (Q.mk Γ D₁) * Groth.ι (Q.mk Γ D₂)) * eN
  have hYZero : Γ ⊢[PRAAx] ZT.eq (numeratorOf y) (ZT.ofNat zero) :=
    positive_integer_cancel (m * D₁ * E₂) (numeratorOf y) (ZT.ofNat zero)
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ hm hD1) hE2) hImCmp
  have hyScalarZero : Γ ⊢[PRAAx] y ≐ scalarZero := by
    refine well_formed_unique y scalarZero hCan.andE₂.andE₂
      (normalize_well_formed _ _ (le_refl one)) ?_
    have eY := ZT.toZ_eq hYZero
    have eS := ZT.toZ_eq (scalar_zero_represents (Γ := Γ) (one : PTm n))
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, Q.mk_one, map_zero, map_one,
      mul_one] at eY eS ⊢
    rw [eY, ← eS]
    ring
  have hQEmb : Γ ⊢[PRAAx] q ≐ embed x := by
    have hRecX : Γ ⊢[PRAAx] RationalArithmetic.recode x ≐ x := by
      unfold RationalArithmetic.recode
      exact normalize_fixed_point x hCan.andE₂.andE₁
    exact hCan.andE₁.eqTrans (congrPairT hRecX.eqSymm hyScalarZero)
  have hReCmp : Γ ⊢[PRAAx]
      ZT.eq ((ZT.ofNat m * numeratorOf x) * ZT.ofNat D₂)
        ((u * ZT.ofNat D₁) * ZT.ofNat D₂) := by
    have eP := ZT.toZ_eq hProd.andE₁
    have hE1eq : Groth.ι (Q.mk Γ E₁) = 1 := by
      have h := natEq hInt.andE₁
      simpa only [Q.mk_one, map_one] using h
    apply ZT.derive
    dsimp only [u, E₁, r, D, D₁, D₂, x, y] at eP hE1eq ⊢
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_one, map_mul, map_one,
      re_mul, re_scale, im_scale, re_one, im_one, eval_re_code, eval_im_code] at eP ⊢
    rw [hE1eq] at eP
    linear_combination eP
  have hReEqZ := positive_integer_cancel D₂ (ZT.ofNat m * numeratorOf x) (u * ZT.ofNat D₁) hD2 hReCmp
  have hAbsEq : Γ ⊢[PRAAx] m * zabs (numeratorOf x) ≐ zabs u * D₁ :=
    ((congrMul (zabs_ofNat m).eqSymm (.eqRefl _)).eqTrans
      (Foundations.GapDecision.zabs_mul (ZT.ofNat m) (numeratorOf x)).eqSymm).eqTrans
      ((zabs_congr (ZT.toZ_eq hReEqZ)).eqTrans
        ((Foundations.GapDecision.zabs_mul u (ZT.ofNat D₁)).eqTrans
          (congrMul (.eqRefl (zabs u)) (zabs_ofNat D₁))))
  have hDvdMul : Γ ⊢[PRAAx] dvd D₁ (m * zabs (numeratorOf x)) :=
    dvd_of_eq' (Common.pos_of_one_le hD1) (hAbsEq.eqTrans (mul_comm (zabs u) D₁))
  have hD1EqOne : Γ ⊢[PRAAx] D₁ ≐ one := by
    refine .orE (lt_or_le D₁ two) ?_ ?_
    · exact le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl D₁) (.eqRefl two) Prf.hyp0)) hD1.wk
    · let d' := monus D₁ two
      let r0 := lpf (succ (succ d'))
      have hss : (le two D₁ :: Γ) ⊢[PRAAx] D₁ ≐ succ (succ d') := succ_succ_of_two_le Prf.hyp0
      have hr0Prime : (le two D₁ :: Γ) ⊢[PRAAx] prime r0 := lpf_prime d'
      have hr0DvdD1 : (le two D₁ :: Γ) ⊢[PRAAx] dvd r0 D₁ :=
        dvd_congr hss.eqSymm (lpf_dvd d').andE₁
      have hr0Pos := Common.pos_of_two_le hr0Prime.andE₁
      have hr0DvdProd : (le two D₁ :: Γ) ⊢[PRAAx] dvd r0 (m * zabs (numeratorOf x)) :=
        dvd_trans' hr0Pos (Common.pos_of_one_le hD1.wk) hr0DvdD1 hDvdMul.wk
      refine .orE (euclid_lemma_at hr0Prime hr0DvdProd) ?_ ?_
      · have hr0DvdP : (dvd r0 m :: le two D₁ :: Γ) ⊢[PRAAx] dvd r0 p :=
          prime_dvd_pw_local (p := p) (e := e) hr0Prime.wk Prf.hyp0
        have hr0EqP := prime_eq_of_dvd_prime hr0Prime.wk hp.wk.wk hr0DvdP
        have hpDvdD1 := dvd_congr_left hr0EqP hr0DvdD1.wk
        exact .botE _ (.impE hLoc.andE₁.andE₁.wk.wk hpDvdD1)
      · have hGcd1 : (dvd r0 (zabs (numeratorOf x)) :: le two D₁ :: Γ) ⊢[PRAAx]
            gcd (zabs (numeratorOf x)) D₁ ≐ one :=
          hCan.andE₂.andE₁.andE₂.andE₂.wk.wk
        have hr0DvdGcd : (dvd r0 (zabs (numeratorOf x)) :: le two D₁ :: Γ) ⊢[PRAAx]
            dvd r0 (gcd (zabs (numeratorOf x)) D₁) :=
          gcd_greatest' hr0Pos.wk Prf.hyp0 hr0DvdD1.wk
        exact .botE _ (.impE (not_dvd_one hr0Prime.andE₁.wk) (dvd_congr hGcd1 hr0DvdGcd))
  exact .andI hD1EqOne hQEmb

theorem integerCells_of_matScale_pow_and_matIntegral {p e A N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hCan : Γ ⊢[PRAAx] canonicalCells A N N)
    (hScaled : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (pw p e)) A N N) N)
    (hLoc : Γ ⊢[PRAAx] matIntegral p A N N) :
    Γ ⊢[PRAAx] integerCells A N := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] with [hp, hCan, hScaled, hLoc]
    using [subst_prime, subst_canonicalCells, subst_integerCells, subst_matScale,
      subst_naturalPoint, subst_ap2, subst_matIntegral, subst_cell]
  have hScaleCell := isIntCell_congr
    (matScale_at (naturalPoint (pw (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift e))))
      (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N))
      (var 1) (var 0) hi hj)
    (integerCells_at hScaled hi hj)
  exact isIntCell_of_mul_pow_isIntCell_and_qIntegral hp (canonical_at hCan hi hj)
    hScaleCell (SpreadCodedPAdicIntegrality.matDivisible_at hLoc hi hj)

private theorem integerCells_diagSplit_scaled {p k N : PTm n} :
    Γ ⊢[PRAAx] integerCells (diagSplit (naturalPoint (p * p)) qone (naturalPoint p) k N) N := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] using [subst_diagSplit, subst_naturalPoint, subst_qone, PTm.subst_mul, subst_cell]
  refine isIntCell_congr (diagSplit_at _ _ _ _ _ _ _ hi hj).eqSymm ?_
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · refine isIntCell_congr (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0).eqSymm ?_
    refine .orE (lt_or_le (var 1) (Syn.shift (Syn.shift k))) ?_ ?_
    · exact isIntCell_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0).eqSymm (isIntCell_natural _)
    · refine .orE (lt_or_le (var 1) (Syn.shift (Syn.shift k) + Syn.shift (Syn.shift k))) ?_ ?_
      · exact isIntCell_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0).eqSymm isIntCell_qone
      · exact isIntCell_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0).eqSymm (isIntCell_natural _)
  · exact isIntCell_congr (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0).eqSymm isIntCell_qzero

private theorem same_matScale_diagSplit {p k N : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx]
      same (matScale (naturalPoint p) (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N N)
        (diagSplit (naturalPoint (p * p)) qone (naturalPoint p) k N) N N := by
  unfold same row
  ipra_enter [hi, hj] with [hp]
    using [subst_matScale, subst_diagSplit, subst_naturalPoint, subst_qone, PTm.subst_mul]
  let p' := Syn.shift (Syn.shift p)
  let k' := Syn.shift (Syn.shift k)
  let N' := Syn.shift (Syn.shift N)
  have hMat : _ ⊢[PRAAx]
      cell (matScale (naturalPoint p') (diagSplit (naturalPoint p') (ofGaussian oneCode p') qone k' N') N' N')
        (var 1) (var 0) ≐
      qmul (naturalPoint p') (splitDiagEntry (naturalPoint p') (ofGaussian oneCode p') qone k' (var 1) (var 0)) :=
    (matScale_at _ _ _ _ _ _ hi hj).eqTrans
      (qmul_congr (.eqRefl _) (diagSplit_at _ _ _ _ _ _ _ hi hj))
  refine hMat.eqTrans (Prf.eqTrans ?_ (diagSplit_at _ _ _ _ _ _ _ hi hj).eqSymm)
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · refine (qmul_congr (.eqRefl _) (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0)).eqTrans
      (Prf.eqTrans ?_ (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0).eqSymm)
    refine .orE (lt_or_le (var 1) k') ?_ ?_
    · exact (qmul_congr (.eqRefl _) (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)).eqTrans
        ((natural_point_mul p' p').eqTrans (splitDiagVal_lt _ _ _ _ _ Prf.hyp0).eqSymm)
    · refine .orE (lt_or_le (var 1) (k' + k')) ?_ ?_
      · exact (qmul_congr (.eqRefl _) (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)).eqTrans
          ((qmul_naturalPoint_ofGaussian_oneCode hp.wk.wk.wk).eqTrans
            (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0).eqSymm)
      · exact (qmul_congr (.eqRefl _) (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)).eqTrans
          ((qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))).eqTrans
            (splitDiagVal_tail _ _ _ _ _ Prf.hyp0).eqSymm)
  · exact (qmul_congr (.eqRefl _) (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0)).eqTrans
      ((qmul_zero_right _).eqTrans (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0).eqSymm)

theorem adapted_split_neighbor_integerCells {G U p k N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hG : Γ ⊢[PRAAx] integerCells G N)
    (hU : Γ ⊢[PRAAx] integerCells U N)
    (hForm : Γ ⊢[PRAAx] splitNeighborForm p k (pull G U N) N) :
    Γ ⊢[PRAAx]
      integerCells (pull (pull G U N) (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N) N := by
  let H := pull G U N
  let S := diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N
  let Sp := diagSplit (naturalPoint (p * p)) qone (naturalPoint p) k N
  let G' := pull H S N
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hPwTwo : Γ ⊢[PRAAx] pw p two ≐ p * p :=
    (pw_succ p one).eqTrans (congrMul (pw_one p) (.eqRefl p))
  have hScalePull : Γ ⊢[PRAAx]
      same (matScale (naturalPoint (pw p two)) G' N N) (pull H Sp N) N N := by
    have hMulNat : Γ ⊢[PRAAx]
        qmul (naturalPoint p) (naturalPoint p) ≐ naturalPoint (pw p two) :=
      (natural_point_mul p p).eqTrans (natural_congr hPwTwo.eqSymm)
    have hSp := same_matScale_diagSplit (Γ := Γ) (k := k) (N := N) hp1
    have hAdj : Γ ⊢[PRAAx]
        same (adjoint (matScale (naturalPoint p) S N N) N N)
          (matScale (naturalPoint p) (adjoint S N N) N N) N N :=
      chain (adjoint_scale (naturalPoint p) S N N)
        (matScale_congr (point_naturalPoint p) (same_refl _ N N))
    have hRHS : Γ ⊢[PRAAx]
        same (pull H (matScale (naturalPoint p) S N N) N)
          (matScale (naturalPoint (pw p two)) G' N N) N N :=
      chain (post _ N hAdj)
        (chain (pre _ N (rightMap_scale_right (naturalPoint p) H S N N N))
          (chain (rightMap_scale_left (naturalPoint p) (adjoint S N N)
              (matScale (naturalPoint p) (rightMap H S N N N) N N) N N N)
            (chain (matScale_congr (.eqRefl _) (rightMap_scale_right (naturalPoint p) (adjoint S N N)
                (rightMap H S N N N) N N N))
              (chain (matScale_mul (naturalPoint p) (naturalPoint p) G' N N)
                (matScale_congr hMulNat (same_refl G' N N))))))
    exact chain (flip hRHS) (pull_congr (same_refl H N N) hSp)
  have hScaledInt : Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (pw p two)) G' N N) N :=
    integerCells_congr_same hScalePull
      (integerCells_pull (integerCells_pull hG hU) integerCells_diagSplit_scaled)
  exact integerCells_of_matScale_pow_and_matIntegral hp
    (rightMap_canonical _ _ N N N) hScaledInt (coded_split_neighbor hp hForm)

end GlobalIntegrality

/-! ## Section 2: Adapted Split-Neighbor Algebra, Two-Sided Inverses, and Coprime Discriminants -/

section AdaptedSplitNeighborAlgebra

def adaptedSplitBasis (U p k N : PTm n) : PTm n :=
  rightMap U (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N N N

def adaptedSplitBasisInv (V p k N : PTm n) : PTm n :=
  rightMap (diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N) V N N N

def adaptedSplitForm (G U p k N : PTm n) : PTm n :=
  pull G (adaptedSplitBasis U p k N) N

def adaptedSplitInv (A V p k N : PTm n) : PTm n :=
  pull A (adjoint (adaptedSplitBasisInv V p k N) N N) N

ipra_subst adaptedSplitBasis
  [subst_rightMap, subst_diagSplit, subst_naturalPoint, subst_qone]
ipra_subst adaptedSplitBasisInv
  [subst_rightMap, subst_diagSplit, subst_naturalPoint, subst_qone]
ipra_subst adaptedSplitForm [subst_pull, subst_adaptedSplitBasis]
ipra_subst adaptedSplitInv [subst_pull, subst_adjoint, subst_adaptedSplitBasisInv]

theorem right_scaled_inv_of_left_scaled_inv {U V c N : PTm n}
    (hc : Γ ⊢[PRAAx] le one c)
    (hU : Γ ⊢[PRAAx] canonicalCells U N N)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (rightMap U V N N N) (matScale (naturalPoint c) (matId N) N N) N N := by
  let invC := ofGaussian oneCode c
  let L := matScale invC V N N
  have hMulInv : Γ ⊢[PRAAx] qmul invC (naturalPoint c) ≐ qone :=
    (qmul_commutative invC (naturalPoint c)).eqTrans (qmul_naturalPoint_ofGaussian_oneCode hc)
  have hMulCInv : Γ ⊢[PRAAx] qmul (naturalPoint c) invC ≐ qone :=
    qmul_naturalPoint_ofGaussian_oneCode hc
  have hLeft : Γ ⊢[PRAAx] same (rightMap L U N N N) (matId N) N N :=
    chain (rightMap_scale_left invC V U N N N)
      (chain (matScale_congr (.eqRefl invC) hVU)
        (chain (matScale_mul invC (naturalPoint c) (matId N) N N)
          (chain (matScale_congr hMulInv (same_refl (matId N) N N))
            (matScale_one (matId N) N N (matId_canonical N)))))
  have hRight := left_inverse_is_right_inverse hU (matScale_canonical invC V N N) hLeft
  have hBack : Γ ⊢[PRAAx]
      same (matScale (naturalPoint c) (rightMap U L N N N) N N) (rightMap U V N N N) N N :=
    chain (matScale_congr (.eqRefl (naturalPoint c)) (rightMap_scale_right invC U V N N N))
      (chain (matScale_mul (naturalPoint c) invC (rightMap U V N N N) N N)
        (chain (matScale_congr hMulCInv (same_refl (rightMap U V N N N) N N))
          (matScale_one (rightMap U V N N N) N N (rightMap_canonical U V N N N))))
  exact chain (flip hBack) (matScale_congr (.eqRefl (naturalPoint c)) hRight)

theorem adaptedSplitBasis_inv_mul {U V p c k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap (adaptedSplitBasisInv V p k N) (adaptedSplitBasis U p k N) N N N)
        (matScale (naturalPoint c) (matId N) N N) N N := by
  let S := diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N
  let Sinv := diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N
  have hSinvS := diagSplit_mul_inv ((qmul_commutative (ofGaussian oneCode p) (naturalPoint p)).eqTrans
    (qmul_naturalPoint_ofGaussian_oneCode hp)) k N
  have p1 := assoc (Γ := Γ) Sinv V (rightMap U S N N N) N N N N
  have p2 := pre (Γ := Γ) Sinv N (flip (assoc V U S N N N N))
  have p3 := pre (Γ := Γ) Sinv N (post S N hVU)
  have p4 := pre (Γ := Γ) Sinv N (rightMap_scale_left (naturalPoint c) (matId N) S N N N)
  have p5 := rightMap_scale_right (Γ := Γ) (naturalPoint c) Sinv (rightMap (matId N) S N N N) N N N
  have p6 := matScale_congr (.eqRefl (naturalPoint c))
    (chain (pre Sinv N (rightMap_id_left S N N (diagSplit_canonical
        (ofGaussian_canonical _ _ (le_refl one)) (ofGaussian_canonical _ _ hp) qone_canonical k N)))
      hSinvS)
  exact chain p1 (chain p2 (chain p3 (chain p4 (chain p5 p6))))

theorem adaptedSplitBasis_mul_inv {U V p c k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap (adaptedSplitBasis U p k N) (adaptedSplitBasisInv V p k N) N N N)
        (matScale (naturalPoint c) (matId N) N N) N N :=
  right_scaled_inv_of_left_scaled_inv hc
    (rightMap_canonical U _ N N N) (adaptedSplitBasis_inv_mul (k := k) hp hVU)

private theorem adaptedSplitBasis_inv_mul_exact {U V p c k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    Γ ⊢[PRAAx] same (rightMap BinvExact B N N N) (matId N) N N := by
  intro B BinvExact
  have hMulInv : Γ ⊢[PRAAx] qmul (ofGaussian oneCode c) (naturalPoint c) ≐ qone :=
    (qmul_commutative (ofGaussian oneCode c) (naturalPoint c)).eqTrans
      (qmul_naturalPoint_ofGaussian_oneCode hc)
  exact chain (rightMap_scale_left (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) B N N N)
    (chain (matScale_congr (.eqRefl _) (adaptedSplitBasis_inv_mul (k := k) hp hVU))
      (chain (matScale_mul (ofGaussian oneCode c) (naturalPoint c) (matId N) N N)
        (chain (matScale_congr hMulInv (same_refl (matId N) N N))
          (matScale_one (matId N) N N (matId_canonical N)))))

private theorem adaptedSplitBasis_mul_inv_exact {U V p c k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N) :
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    Γ ⊢[PRAAx] same (rightMap B BinvExact N N N) (matId N) N N :=
  left_inverse_is_right_inverse (rightMap_canonical U _ N N N)
    (matScale_canonical _ _ N N) (adaptedSplitBasis_inv_mul_exact (k := k) hp hc hVU)

theorem adaptedSplitForm_eq_pull (G U p k N : PTm n) :
    Γ ⊢[PRAAx]
      same (adaptedSplitForm G U p k N)
        (pull (pull G U N) (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N) N N :=
  compose G U (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N

theorem adaptedSplitForm_integerCells {G U p k N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hG : Γ ⊢[PRAAx] integerCells G N)
    (hU : Γ ⊢[PRAAx] integerCells U N)
    (hForm : Γ ⊢[PRAAx] splitNeighborForm p k (pull G U N) N) :
    Γ ⊢[PRAAx] integerCells (adaptedSplitForm G U p k N) N :=
  integerCells_congr_same (adaptedSplitForm_eq_pull G U p k N)
    (adapted_split_neighbor_integerCells hp hG hU hForm)

theorem adapted_split_neighbor_gram_inv {G A F U V d p c k bRows N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let G' := adaptedSplitForm G U p k N
    let A' := adaptedSplitInv A V p k N
    let F' := rightMap F (adjoint (adaptedSplitBasisInv V p k N) N N) bRows N N
    Γ ⊢[PRAAx]
      same (adjoint G' N N) G' N N ⋏
      same A' (gram F' bRows N) N N ⋏
      same (rightMap A' G' N N N) (matScale (naturalPoint (c * c * d)) (matId N) N N) N N := by
  intro G' A' F'
  let B := adaptedSplitBasis U p k N
  let Binv := adaptedSplitBasisInv V p k N
  let BinvAdj := adjoint Binv N N
  have hBcan : Γ ⊢[PRAAx] canonicalCells B N N := rightMap_canonical U _ N N N
  have hBinvCan : Γ ⊢[PRAAx] canonicalCells Binv N N := rightMap_canonical _ V N N N
  have hAdjAdj : Γ ⊢[PRAAx] same (adjoint BinvAdj N N) Binv N N := adjoint_adjoint_canonical hBinvCan
  have hBinvB := adaptedSplitBasis_inv_mul (k := k) hp hVU
  have hBBinv := adaptedSplitBasis_mul_inv (k := k) hp hc hVU
  have hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N := self_adjoint_pull B hGsa
  have hA'gram : Γ ⊢[PRAAx] same A' (gram F' bRows N) N N := by
    have p1 := post (Γ := Γ) F' N (reverse_product F BinvAdj bRows N N)
    have p2 := assoc (Γ := Γ) (adjoint BinvAdj N N) (adjoint F bRows N) F' N N bRows N
    have p3 := pre (Γ := Γ) (adjoint BinvAdj N N) N
      (flip (assoc (adjoint F bRows N) F BinvAdj N bRows N N))
    have p4 := pre (Γ := Γ) (adjoint BinvAdj N N) N (post BinvAdj N (flip hAgram))
    exact flip (chain p1 (chain p2 (chain p3 p4)))
  have hA'G' : Γ ⊢[PRAAx]
      same (rightMap A' G' N N N) (matScale (naturalPoint (c * c * d)) (matId N) N N) N N := by
    have step1 := chain
      (post G' N (post (rightMap A BinvAdj N N N) N hAdjAdj))
      (assoc Binv (rightMap A BinvAdj N N N) G' N N N N)
    have step2 := pre (Γ := Γ) Binv N (assoc A BinvAdj G' N N N N)
    have step3 := pre (Γ := Γ) Binv N (pre (Γ := Γ) A N (flip (assoc BinvAdj (adjoint B N N) (rightMap G B N N N) N N N N)))
    have hAdjProd : Γ ⊢[PRAAx]
        same (rightMap BinvAdj (adjoint B N N) N N N) (matScale (naturalPoint c) (matId N) N N) N N :=
      chain (flip (reverse_product B Binv N N N))
        (chain (star hBBinv)
          (chain (adjoint_scale (naturalPoint c) (matId N) N N)
            (matScale_congr (point_naturalPoint c) (adjoint_id N))))
    have step4 := pre Binv N (pre A N (post (rightMap G B N N N) N hAdjProd))
    have step5 := pre (Γ := Γ) Binv N (pre (Γ := Γ) A N (rightMap_scale_left (naturalPoint c) (matId N) (rightMap G B N N N) N N N))
    have step6 := pre (Γ := Γ) Binv N (pre (Γ := Γ) A N (matScale_congr (.eqRefl (naturalPoint c))
      (rightMap_id_left (rightMap G B N N N) N N (rightMap_canonical G B N N N))))
    have step7 := pre (Γ := Γ) Binv N (rightMap_scale_right (naturalPoint c) A (rightMap G B N N N) N N N)
    have step8 := pre (Γ := Γ) Binv N (matScale_congr (.eqRefl (naturalPoint c)) (flip (assoc A G B N N N N)))
    have step9 := pre Binv N (matScale_congr (.eqRefl (naturalPoint c)) (post B N hAG))
    have step10 := pre (Γ := Γ) Binv N (matScale_congr (.eqRefl (naturalPoint c))
      (rightMap_scale_left (naturalPoint d) (matId N) B N N N))
    have step11 := pre Binv N (matScale_congr (.eqRefl (naturalPoint c))
      (matScale_congr (.eqRefl (naturalPoint d)) (rightMap_id_left B N N hBcan)))
    have step12 := pre (Γ := Γ) Binv N (matScale_mul (naturalPoint c) (naturalPoint d) B N N)
    have step13 := rightMap_scale_right (Γ := Γ) (qmul (naturalPoint c) (naturalPoint d)) Binv B N N N
    have step14 := matScale_congr (.eqRefl (qmul (naturalPoint c) (naturalPoint d))) hBinvB
    have step15 := matScale_mul (Γ := Γ) (qmul (naturalPoint c) (naturalPoint d)) (naturalPoint c) (matId N) N N
    have hCoeff : Γ ⊢[PRAAx]
        qmul (qmul (naturalPoint c) (naturalPoint d)) (naturalPoint c) ≐ naturalPoint (c * c * d) :=
      (qmul_congr (natural_point_mul c d) (.eqRefl _)).eqTrans
        ((natural_point_mul (c * d) c).eqTrans (natural_congr (by ipra_ring)))
    have step16 := matScale_congr hCoeff (same_refl (matId N) N N)
    exact chain step1 (chain step2 (chain step3 (chain step4 (chain step5 (chain step6
      (chain step7 (chain step8 (chain step9 (chain step10 (chain step11 (chain step12
        (chain step13 (chain step14 (chain step15 step16))))))))))))))
  exact .andI hG'sa (.andI hA'gram hA'G')

theorem adapted_split_neighbor_definite {G A F U V X d p c k bRows N M i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X N M) (rightMap (adaptedSplitForm G U p k N) X N N M) M N M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hc) hd
  exact coded_gram_inv_definite hScale hXcan hInv.andE₁ hInv.andE₂.andE₁ hInv.andE₂.andE₂ hi hj hZero

theorem adapted_split_neighbor_isometry_bound {G A F U V X G0 d p c k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIso : Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X N) G0 N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let A' := adaptedSplitInv A V p k N
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell G0 j j))
        (qmul (naturalPoint (c * c * d)) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hc) hd
  exact coded_isometry_entry_bound_of_gram_inv hScale hXcan
    hInv.andE₁ hInv.andE₂.andE₁ hInv.andE₂.andE₂ hIso hi hj

theorem adapted_split_neighbor_det_eq (G U p k N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx]
      scalarDet (adaptedSplitForm G U p k N) N ≐
        qmul (point (scalarDet U N)) (qmul (scalarDet G N) (scalarDet U N)) :=
  (scalarDet_of_same _ _ N (adaptedSplitForm_eq_pull G U p k N)).eqTrans
    ((coded_split_neighbor_det p k (pull G U N) N hp hk).eqTrans (scalarDet_pull G U N))

theorem adapted_split_neighbor_det_nonzero {G A F U V d p c k bRows N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] neg (scalarDet (adaptedSplitForm G U p k N) N ≐ qzero) := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hc) hd
  exact coded_det_nonzero_of_scaled_inv hScale hInv.andE₂.andE₂

theorem adapted_split_neighbor_automorphism_det_norm_one {G A F U V X d p c k bRows N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hAuto : Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X N) (adaptedSplitForm G U p k N) N N) :
    Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hc) hd
  exact coded_automorphism_det_norm_one_of_scaled_inv hScale hInv.andE₂.andE₂ hAuto

theorem adapted_split_neighbor_isometry_two_sided_inverse {G A F U V G0 X d p c k bRows N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIso : Γ ⊢[PRAAx] same (pull G0 X N) (adaptedSplitForm G U p k N) N N) :
    let A' := adaptedSplitInv A V p k N
    let X_L := matScale (ofGaussian oneCode (c * c * d))
      (rightMap (rightMap A' (adjoint X N N) N N N) G0 N N N) N N
    Γ ⊢[PRAAx] same (rightMap X_L X N N N) (matId N) N N ⋏ same (rightMap X X_L N N N) (matId N) N N := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hc) hd
  exact coded_isometry_two_sided_inverse hScale hXcan hIso hInv.andE₂.andE₂

theorem adapted_split_neighbor_isometry_reverse {G A F U V G0 X d p c k bRows N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hG0can : Γ ⊢[PRAAx] canonicalCells G0 N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIso : Γ ⊢[PRAAx] same (pull G0 X N) (adaptedSplitForm G U p k N) N N) :
    let A' := adaptedSplitInv A V p k N
    let X_L := matScale (ofGaussian oneCode (c * c * d))
      (rightMap (rightMap A' (adjoint X N N) N N N) G0 N N N) N N
    Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X_L N) G0 N N := by
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp hc hVU hGsa hAgram hAG
  have hScale : Γ ⊢[PRAAx] le one (c * c * d) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hc) hd
  exact coded_isometry_reverse hScale hG0can hXcan hIso hInv.andE₂.andE₂

private theorem detDisc_of_scalarDet_eq_naturalPoint {A m N : PTm n}
    (h : Γ ⊢[PRAAx] scalarDet A N ≐ naturalPoint m) :
    Γ ⊢[PRAAx] detDisc A N ≐ m := by
  let x := numeratorOf (fstT (scalarDet A N))
  have hInt : Γ ⊢[PRAAx] isIntCell (scalarDet A N) :=
    isIntCell_congr h.eqSymm (isIntCell_natural m)
  have hSigned : Γ ⊢[PRAAx] signed m zero ≐ signed x.pos x.neg :=
    (natural_signed m).eqSymm.eqTrans (h.eqSymm.eqTrans (eq_signed_of_isIntCell hInt))
  have hBal : Γ ⊢[PRAAx] m + x.neg ≐ x.pos + zero := signed_balance hSigned
  have hLe : Γ ⊢[PRAAx] le x.neg x.pos :=
    le_congr (.eqRefl x.neg) ((add_comm x.neg m).eqTrans (hBal.eqTrans (add_zero x.pos)))
      (le_add_right x.neg m)
  have hEq : Γ ⊢[PRAAx] x.pos ≐ x.neg + monus x.pos x.neg := eq_add_of_le hLe
  have e1 := natEq hBal
  have e2 := natEq hEq
  simp only [Q.mk_add, Q.mk_zero, map_add, map_zero] at e1 e2
  apply deriveNat
  unfold detDisc detPos detNeg
  dsimp only [x] at e1 e2 ⊢
  linear_combination -e1 - e2

theorem adapted_split_neighbor_detDisc_eq {G U p k N : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hGint : Γ ⊢[PRAAx] integerCells G N)
    (hUint : Γ ⊢[PRAAx] integerCells U N)
    (hGpos : Γ ⊢[PRAAx] positive (scalarDet G N)) :
    let uAbs := zabs (numeratorOf (fstT (scalarDet U N)))
    Γ ⊢[PRAAx]
      scalarDet (adaptedSplitForm G U p k N) N ≐ naturalPoint (uAbs * uAbs * detDisc G N) ⋏
      detDisc (adaptedSplitForm G U p k N) N ≐ uAbs * uAbs * detDisc G N := by
  intro uAbs
  let u := scalarDet U N
  have hUintDet := isIntCell_scalarDet hUint
  have hGdetNat : Γ ⊢[PRAAx] scalarDet G N ≐ naturalPoint (detDisc G N) :=
    (scalarDet_nonneg_signed hGint hGpos).eqTrans (natural_signed _).eqSymm
  have hDetNat : Γ ⊢[PRAAx]
      scalarDet (adaptedSplitForm G U p k N) N ≐ naturalPoint (uAbs * uAbs * detDisc G N) :=
    (adapted_split_neighbor_det_eq G U p k N hp hk).eqTrans
      (((qmul_congr (isIntCell_point hUintDet) (qmul_congr hGdetNat (.eqRefl u))).eqTrans
        (by ipra_gauss_eq :
          Γ ⊢[PRAAx] qmul u (qmul (naturalPoint (detDisc G N)) u) ≐
            qmul (qmul u u) (naturalPoint (detDisc G N)))).eqTrans
        ((qmul_congr (isIntCell_sq hUintDet) (.eqRefl _)).eqTrans (natural_point_mul _ _)))
  exact .andI hDetNat (detDisc_of_scalarDet_eq_naturalPoint hDetNat)

theorem adapted_split_neighbor_discriminant_coprime {G U V p c k N r : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hr : Γ ⊢[PRAAx] prime r)
    (hGint : Γ ⊢[PRAAx] integerCells G N)
    (hUint : Γ ⊢[PRAAx] integerCells U N)
    (hVint : Γ ⊢[PRAAx] integerCells V N)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGpos : Γ ⊢[PRAAx] positive (scalarDet G N))
    (hCopG : Γ ⊢[PRAAx] neg (rem (detDisc G N) r ≐ zero))
    (hCopC : Γ ⊢[PRAAx] neg (rem c r ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (detDisc (adaptedSplitForm G U p k N) N) r ≐ zero) := by
  let uAbs := zabs (numeratorOf (fstT (scalarDet U N)))
  let vAbs := zabs (numeratorOf (fstT (scalarDet V N)))
  have hDetDisc := adapted_split_neighbor_detDisc_eq (p := p) (k := k) hp hk hGint hUint hGpos
  have hDetProd : Γ ⊢[PRAAx] qmul (scalarDet V N) (scalarDet U N) ≐ naturalPoint (pw c N) :=
    (scalarDet_rightMap V U N).eqSymm.eqTrans
      ((scalarDet_of_same _ _ N hVU).eqTrans (scalarDet_matScale_id c N))
  have hAbsProd : Γ ⊢[PRAAx] vAbs * uAbs ≐ pw c N :=
    isIntCell_mul_eq_naturalPoint (isIntCell_scalarDet hVint) (isIntCell_scalarDet hUint) hDetProd
  have hNoDvdU : Γ ⊢[PRAAx] neg (dvd r uAbs) := by
    refine .impI ?_
    have hrPos := Common.pos_of_two_le hr.andE₁
    have hDvdPw : (dvd r uAbs :: Γ) ⊢[PRAAx] dvd r (pw c N) :=
      dvd_congr ((mul_comm uAbs vAbs).eqTrans hAbsProd.wk) (dvd_mul' hrPos.wk vAbs Prf.hyp0)
    exact .impE hCopC.wk (prime_dvd_pw_local hr.wk hDvdPw)
  refine .impI ?_
  have hDvdProd : _ ⊢[PRAAx] dvd r (uAbs * uAbs * detDisc G N) :=
    dvd_congr hDetDisc.andE₂.wk Prf.hyp0
  refine .orE (euclid_lemma_at hr.wk hDvdProd) ?_ (.impE hCopG.wk.wk Prf.hyp0)
  exact .orE (euclid_lemma_at hr.wk.wk Prf.hyp0)
    (.impE hNoDvdU.wk.wk.wk Prf.hyp0) (.impE hNoDvdU.wk.wk.wk Prf.hyp0)

end AdaptedSplitNeighborAlgebra

/-! ## Section 3: Adapted Trace Family and `𝒪_K`-Hermitian Isometry Equivalence -/

section AdaptedTraceFamily

def adaptedOmega (U V p k W c : PTm n) : PTm n :=
  matScale (ofGaussian oneCode c)
    (rightMap (adaptedSplitBasisInv V p k (two * W))
      (rightMap (omegaMat W) (adaptedSplitBasis U p k (two * W)) (two * W) (two * W) (two * W))
      (two * W) (two * W) (two * W))
    (two * W) (two * W)

def adaptedTracePartner (G U p k W : PTm n) : PTm n :=
  pull (rightMap G (omegaMat W) (two * W) (two * W) (two * W))
    (adaptedSplitBasis U p k (two * W)) (two * W)

ipra_subst adaptedOmega [subst_matScale, subst_rightMap, subst_adaptedSplitBasisInv,
  subst_adaptedSplitBasis, SpreadCodedTraceFamily.subst_omegaMat, subst_naturalPoint, PTm.subst_mul]
ipra_subst adaptedTracePartner [subst_pull, subst_rightMap, subst_adaptedSplitBasis,
  SpreadCodedTraceFamily.subst_omegaMat, PTm.subst_mul]

private theorem adaptedOmega_eq {U V p k W c : PTm n} :
    let N := two * W
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    Γ ⊢[PRAAx]
      same (rightMap BinvExact (rightMap (omegaMat W) B N N N) N N N) (adaptedOmega U V p k W c) N N :=
  rightMap_scale_left (ofGaussian oneCode c) (adaptedSplitBasisInv V p k (two * W))
    (rightMap (omegaMat W) (adaptedSplitBasis U p k (two * W)) (two * W) (two * W) (two * W))
    (two * W) (two * W) (two * W)

private theorem sandwich_mul {L M1 M2 B BinvExact N : PTm n}
    (hM1 : Γ ⊢[PRAAx] canonicalCells M1 N N)
    (hBBinv : Γ ⊢[PRAAx] same (rightMap B BinvExact N N N) (matId N) N N) :
    Γ ⊢[PRAAx]
      same
        (rightMap (rightMap L (rightMap M1 B N N N) N N N)
          (rightMap BinvExact (rightMap M2 B N N N) N N N) N N N)
        (rightMap L (rightMap (rightMap M1 M2 N N N) B N N N) N N N) N N := by
  let R1 := rightMap M1 B N N N
  let R2 := rightMap M2 B N N N
  have p1 := assoc (Γ := Γ) L R1 (rightMap BinvExact R2 N N N) N N N N
  have p2 := pre (Γ := Γ) L N (flip (assoc R1 BinvExact R2 N N N N))
  have p3 := pre (Γ := Γ) L N (post R2 N (assoc M1 B BinvExact N N N N))
  have p4 := pre (Γ := Γ) L N (post R2 N (chain (pre M1 N hBBinv) (rightMap_id_right M1 N N hM1)))
  have p5 := pre (Γ := Γ) L N (flip (assoc M1 M2 B N N N N))
  exact chain p1 (chain p2 (chain p3 (chain p4 p5)))

theorem adaptedOmega_quadratic {U V p c k W : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * W) (two * W) (two * W))
        (matScale (naturalPoint c) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W)) :
    let N := two * W
    let Ω' := adaptedOmega U V p k W c
    Γ ⊢[PRAAx]
      same (matAdd (rightMap Ω' Ω' N N N) (matScale (naturalPoint (num 2310)) (matId N) N N) N N) Ω' N N := by
  intro N Ω'
  let Ω := omegaMat W
  let B := adaptedSplitBasis U p k N
  let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
  have hBcan : Γ ⊢[PRAAx] canonicalCells B N N := rightMap_canonical U _ N N N
  have hΩcan : Γ ⊢[PRAAx] canonicalCells Ω N N := omegaMat_canonical W
  have hBinvB := adaptedSplitBasis_inv_mul_exact (k := k) hp hc hVU
  have hBBinv := adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU
  have hOmEq : Γ ⊢[PRAAx] same Ω' (rightMap BinvExact (rightMap Ω B N N N) N N N) N N :=
    flip (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c))
  have hSq : Γ ⊢[PRAAx]
      same (rightMap Ω' Ω' N N N) (rightMap BinvExact (rightMap (rightMap Ω Ω N N N) B N N N) N N N) N N :=
    chain (post Ω' N hOmEq)
      (chain (pre (rightMap BinvExact (rightMap Ω B N N N) N N N) N hOmEq)
        (sandwich_mul hΩcan hBBinv))
  have hSc : Γ ⊢[PRAAx]
      same (matScale (naturalPoint (num 2310)) (matId N) N N)
        (rightMap BinvExact (rightMap (matScale (naturalPoint (num 2310)) (matId N) N N) B N N N) N N N) N N :=
    flip (chain (pre BinvExact N (rightMap_scale_left (naturalPoint (num 2310)) (matId N) B N N N))
      (chain (pre BinvExact N (matScale_congr (.eqRefl _) (rightMap_id_left B N N hBcan)))
        (chain (rightMap_scale_right (naturalPoint (num 2310)) BinvExact B N N N)
          (matScale_congr (.eqRefl _) hBinvB))))
  exact chain (matAdd_congr hSq hSc)
    (chain (flip (rightMap_add_right BinvExact
        (rightMap (rightMap Ω Ω N N N) B N N N)
        (rightMap (matScale (naturalPoint (num 2310)) (matId N) N N) B N N N) N N N))
      (chain (pre BinvExact N (flip (rightMap_add_left (rightMap Ω Ω N N N)
          (matScale (naturalPoint (num 2310)) (matId N) N N) B N N N)))
        (chain (pre BinvExact N (post B N (omegaMat_quadratic W)))
          (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c)))))

theorem adaptedTracePartner_eq_rightMap {G U V p c k W : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hG : Γ ⊢[PRAAx] canonicalCells G (two * W) (two * W))
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * W) (two * W) (two * W))
        (matScale (naturalPoint c) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W)) :
    let N := two * W
    Γ ⊢[PRAAx]
      same (rightMap (adaptedSplitForm G U p k N) (adaptedOmega U V p k W c) N N N)
        (adaptedTracePartner G U p k W) N N :=
  chain (pre (adaptedSplitForm G U p k (two * W)) (two * W)
      (flip (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c))))
    (sandwich_mul hG (adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU))

theorem adapted_split_neighbor_to_base_cm_hermitian {H0 H1 H0' H1' A U X d p k W : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hH0 : Γ ⊢[PRAAx] canonicalCells H0 W W)
    (hH1 : Γ ⊢[PRAAx] canonicalCells H1 W W)
    (hAG : Γ ⊢[PRAAx]
      same (rightMap A (codedTraceForm H0 H1 W) (two * W) (two * W) (two * W))
        (matScale (naturalPoint d) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hIso : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (codedTraceForm H0' H1' W) U p k (two * W)) X (two * W))
        (codedTraceForm H0 H1 W) (two * W) (two * W))
    (hIsoΩ : Γ ⊢[PRAAx]
      same (pull (adaptedTracePartner (codedTraceForm H0' H1' W) U p k W) X (two * W))
        (rightMap (codedTraceForm H0 H1 W) (omegaMat W) (two * W) (two * W) (two * W))
        (two * W) (two * W)) :
    let N := two * W
    let Y := rightMap (adaptedSplitBasis U p k N) X N N N
    let F0 := unrealify0 Y W
    let F1 := unrealify1 Y W
    Γ ⊢[PRAAx]
      same Y (codedRealify F0 F1 W) N N ⋏
      same (okPull0 H0' H1' F0 F1 W) H0 W W ⋏
      same (okPull1 H0' H1' F0 F1 W) H1 W W := by
  intro N Y F0 F1
  dsimp only [adaptedSplitForm] at hIso
  dsimp only [adaptedTracePartner] at hIsoΩ
  have hIsoY := chain (compose (codedTraceForm H0' H1' W) (adaptedSplitBasis U p k N) X N) hIso
  have hIsoYΩ := chain
    (compose (rightMap (codedTraceForm H0' H1' W) (omegaMat W) N N N) (adaptedSplitBasis U p k N) X N)
    hIsoΩ
  exact coded_cm_hermitian_of_trace_family hd hH0 hH1 (rightMap_canonical _ _ N N N) hAG hIsoY hIsoYΩ

private theorem conjugate_pair_pull {G B BinvExact X N : PTm n}
    (hGcan : Γ ⊢[PRAAx] canonicalCells G N N)
    (hBinvB : Γ ⊢[PRAAx] same (rightMap BinvExact B N N N) (matId N) N N)
    (hBBinv : Γ ⊢[PRAAx] same (rightMap B BinvExact N N N) (matId N) N N)
    (hAuto : Γ ⊢[PRAAx] same (pull (pull G B N) X N) (pull G B N) N N) :
    let Z := rightMap (rightMap B X N N N) BinvExact N N N
    Γ ⊢[PRAAx] same (pull G Z N) G N N := by
  intro Z
  have hZB : Γ ⊢[PRAAx] same (rightMap Z B N N N) (rightMap B X N N N) N N :=
    chain (assoc (rightMap B X N N N) BinvExact B N N N N)
      (chain (pre (rightMap B X N N N) N hBinvB)
        (rightMap_id_right (rightMap B X N N N) N N (rightMap_canonical B X N N N)))
  have hLift : Γ ⊢[PRAAx] same (pull (pull G Z N) B N) (pull G B N) N N :=
    chain (flip (compose G Z B N))
      (chain (pull_congr (same_refl G N N) hZB)
        (chain (compose G B X N) hAuto))
  have hCancelLHS : Γ ⊢[PRAAx] same (pull (pull (pull G Z N) B N) BinvExact N) (pull G Z N) N N :=
    chain (flip (compose (pull G Z N) B BinvExact N))
      (chain (pull_congr (same_refl (pull G Z N) N N) hBBinv)
        (coded_isometry_refl (pull G Z N) N (rightMap_canonical _ _ N N N)))
  have hCancelRHS : Γ ⊢[PRAAx] same (pull (pull G B N) BinvExact N) G N N :=
    chain (flip (compose G B BinvExact N))
      (chain (pull_congr (same_refl G N N) hBBinv)
        (coded_isometry_refl G N hGcan))
  exact chain (flip hCancelLHS) (chain (pull_congr hLift (same_refl BinvExact N N)) hCancelRHS)

private theorem adapted_commute_of_base_commute {X Z Ω Ω' B BinvExact N : PTm n}
    (hOmEq : Γ ⊢[PRAAx] same Ω' (rightMap BinvExact (rightMap Ω B N N N) N N N) N N)
    (hBinvB : Γ ⊢[PRAAx] same (rightMap BinvExact B N N N) (matId N) N N)
    (hZDef : Γ ⊢[PRAAx] same Z (rightMap (rightMap B X N N N) BinvExact N N N) N N)
    (hCommZ : Γ ⊢[PRAAx] same (rightMap Z Ω N N N) (rightMap Ω Z N N N) N N) :
    Γ ⊢[PRAAx] same (rightMap X Ω' N N N) (rightMap Ω' X N N N) N N := by
  have hXBinv : Γ ⊢[PRAAx] same (rightMap X BinvExact N N N) (rightMap BinvExact Z N N N) N N := by
    have p1 := flip (rightMap_id_left (Γ := Γ) (rightMap X BinvExact N N N) N N
      (rightMap_canonical X BinvExact N N N))
    have p2 := post (rightMap X BinvExact N N N) N (flip hBinvB)
    have p3 := assoc (Γ := Γ) BinvExact B (rightMap X BinvExact N N N) N N N N
    have p4 := pre BinvExact N (flip (assoc (Γ := Γ) B X BinvExact N N N N))
    have p5 := pre BinvExact N (flip hZDef)
    exact chain p1 (chain p2 (chain p3 (chain p4 p5)))
  have hZB : Γ ⊢[PRAAx] same (rightMap Z B N N N) (rightMap B X N N N) N N :=
    chain (post B N hZDef)
      (chain (assoc (Γ := Γ) (rightMap B X N N N) BinvExact B N N N N)
        (chain (pre (rightMap B X N N N) N hBinvB)
          (rightMap_id_right (rightMap B X N N N) N N (rightMap_canonical B X N N N))))
  have hLHS : Γ ⊢[PRAAx]
      same (rightMap X Ω' N N N) (rightMap BinvExact (rightMap (rightMap Z Ω N N N) B N N N) N N N) N N :=
    chain (pre X N hOmEq)
      (chain (flip (assoc X BinvExact (rightMap Ω B N N N) N N N N))
        (chain (post (rightMap Ω B N N N) N hXBinv)
          (chain (assoc BinvExact Z (rightMap Ω B N N N) N N N N)
            (pre BinvExact N (flip (assoc Z Ω B N N N N))))))
  have hRHS : Γ ⊢[PRAAx]
      same (rightMap Ω' X N N N) (rightMap BinvExact (rightMap (rightMap Ω Z N N N) B N N N) N N N) N N :=
    chain (post X N hOmEq)
      (chain (assoc BinvExact (rightMap Ω B N N N) X N N N N)
        (chain (pre BinvExact N (assoc Ω B X N N N N))
          (chain (pre BinvExact N (pre Ω N (flip hZB)))
            (pre BinvExact N (flip (assoc Ω Z B N N N N))))))
  exact chain hLHS (chain (pre BinvExact N (post B N hCommZ)) (flip hRHS))

theorem adapted_split_neighbor_automorphism_cm_hermitian {H0 H1 A U V X d p c k W : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hH0 : Γ ⊢[PRAAx] canonicalCells H0 W W)
    (hH1 : Γ ⊢[PRAAx] canonicalCells H1 W W)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * W) (two * W) (two * W))
        (matScale (naturalPoint c) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hAG : Γ ⊢[PRAAx]
      same (rightMap A (codedTraceForm H0 H1 W) (two * W) (two * W) (two * W))
        (matScale (naturalPoint d) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hAuto : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (codedTraceForm H0 H1 W) U p k (two * W)) X (two * W))
        (adaptedSplitForm (codedTraceForm H0 H1 W) U p k (two * W)) (two * W) (two * W))
    (hAutoΩ : Γ ⊢[PRAAx]
      same (pull (adaptedTracePartner (codedTraceForm H0 H1 W) U p k W) X (two * W))
        (adaptedTracePartner (codedTraceForm H0 H1 W) U p k W) (two * W) (two * W)) :
    let N := two * W
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    let Z := rightMap (rightMap B X N N N) BinvExact N N N
    let F0 := unrealify0 Z W
    let F1 := unrealify1 Z W
    let Ω' := adaptedOmega U V p k W c
    Γ ⊢[PRAAx]
      same (rightMap X Ω' N N N) (rightMap Ω' X N N N) N N ⋏
      same Z (codedRealify F0 F1 W) N N ⋏
      same (okPull0 H0 H1 F0 F1 W) H0 W W ⋏
      same (okPull1 H0 H1 F0 F1 W) H1 W W := by
  intro N B BinvExact Z F0 F1 Ω'
  let G := codedTraceForm H0 H1 W
  let Ω := omegaMat W
  dsimp only [adaptedSplitForm] at hAuto
  dsimp only [adaptedTracePartner] at hAutoΩ
  have hBinvB := adaptedSplitBasis_inv_mul_exact (k := k) hp hc hVU
  have hBBinv := adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU
  have hIsoZ := conjugate_pair_pull (codedTraceForm_canonical H0 H1 W) hBinvB hBBinv hAuto
  have hIsoZΩ := conjugate_pair_pull (rightMap_canonical G Ω N N N) hBinvB hBBinv hAutoΩ
  have hCommZ := coded_commute_of_two_forms_general hd (rightMap_canonical _ _ N N N)
    (omegaMat_canonical W) hAG hIsoZ hIsoZΩ
  have hCommX := adapted_commute_of_base_commute
    (flip (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c)))
    hBinvB (same_refl Z N N) hCommZ
  have hCM := coded_cm_hermitian_of_trace_family hd hH0 hH1 (rightMap_canonical _ _ N N N) hAG hIsoZ hIsoZΩ
  exact .andI hCommX hCM

theorem adapted_split_neighbor_automorphism_of_cm_hermitian {H0 H1 F0 F1 U V p c k W : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * W) (two * W) (two * W))
        (matScale (naturalPoint c) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hF0 : Γ ⊢[PRAAx] canonicalCells F0 W W)
    (hF1 : Γ ⊢[PRAAx] canonicalCells F1 W W)
    (h0 : Γ ⊢[PRAAx] same (okPull0 H0 H1 F0 F1 W) H0 W W)
    (h1 : Γ ⊢[PRAAx] same (okPull1 H0 H1 F0 F1 W) H1 W W) :
    let N := two * W
    let G := codedTraceForm H0 H1 W
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    let X := rightMap BinvExact (rightMap (codedRealify F0 F1 W) B N N N) N N N
    Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm G U p k N) X N) (adaptedSplitForm G U p k N) N N ⋏
      same (pull (adaptedTracePartner G U p k W) X N) (adaptedTracePartner G U p k W) N N := by
  intro N G B BinvExact X
  let R := codedRealify F0 F1 W
  have hBX : Γ ⊢[PRAAx] same (rightMap B X N N N) (rightMap R B N N N) N N := by
    have hBBinv := adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU
    exact chain (flip (assoc B BinvExact (rightMap R B N N N) N N N N))
      (chain (post (rightMap R B N N N) N hBBinv)
        (rightMap_id_left (rightMap R B N N N) N N (rightMap_canonical R B N N N)))
  have hFam := coded_trace_family_of_hermitian_isometry (H0' := H0) (H1' := H1) hF0 hF1 h0 h1
  dsimp only [adaptedSplitForm, adaptedTracePartner]
  have hG' := chain (flip (compose G B X N))
    (chain (pull_congr (same_refl G N N) hBX)
      (chain (compose G R B N) (pull_congr hFam.andE₁ (same_refl B N N))))
  let GΩ := rightMap G (omegaMat W) N N N
  have hG'Ω := chain (flip (compose GΩ B X N))
    (chain (pull_congr (same_refl GΩ N N) hBX)
      (chain (compose GΩ R B N) (pull_congr hFam.andE₂ (same_refl B N N))))
  exact .andI hG' hG'Ω

end AdaptedTraceFamily

/-! ## Section 4: Explicit Adapted Diagonal Caps and Integer Search Boxes -/

section AdaptedSplitNeighborBoxes

theorem adaptedSplitInv_eq_pull_Sinv (A V p k N : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx]
      same (adaptedSplitInv A V p k N)
        (pull (pull A (adjoint V N N) N)
          (diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N) N) N N := by
  let Sinv := diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N
  have hAdj : Γ ⊢[PRAAx]
      same (adjoint (adaptedSplitBasisInv V p k N) N N) (rightMap (adjoint V N N) Sinv N N N) N N :=
    chain (reverse_product Sinv V N N N)
      (pre (adjoint V N N) N (diagSplit_self_adjoint (point_ofGaussian_oneCode hp) (point_naturalPoint p) point_one k N))
  exact chain (pull_congr (same_refl A N N) hAdj) (compose A (adjoint V N N) Sinv N)

theorem adapted_split_form_diag_cap {G U B_H p k N j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagEq : Γ ⊢[PRAAx] cell (pull G U N) j j ≐ naturalPoint (natVal (cell (pull G U N) j j)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell (pull G U N) j j)) B_H) :
    let G' := adaptedSplitForm G U p k N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B_H)) (cell G' j j)) ⋏
      canonical (cell G' j j) ⋏
      positive (cell G' j j) := by
  intro G'
  have hS := split_neighbor_diag_upper_S (G := pull G U N) (B := B_H) (k := k) hp hj hDiagEq hDiagLe
  have hCell := read (adaptedSplitForm_eq_pull G U p k N) hj hj
  exact .andI
    (positive_congr (qsub_congr (.eqRefl _) hCell.eqSymm) hS.andE₁)
    (.andI (canonical_congr hCell hS.andE₂.andE₁)
      (positive_congr hCell.eqSymm hS.andE₂.andE₂))

theorem adapted_split_inv_diag_cap {A V B_AU p k N i : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hDiagEq : Γ ⊢[PRAAx]
      cell (pull A (adjoint V N N) N) i i ≐ naturalPoint (natVal (cell (pull A (adjoint V N N) N) i i)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell (pull A (adjoint V N N) N) i i)) B_AU) :
    let A' := adaptedSplitInv A V p k N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B_AU)) (cell A' i i)) ⋏
      canonical (cell A' i i) ⋏
      positive (cell A' i i) := by
  intro A'
  have hS := split_neighbor_diag_upper_Sinv (G := pull A (adjoint V N N) N) (B := B_AU)
    (k := k) hp hi hDiagEq hDiagLe
  have hCell := read (adaptedSplitInv_eq_pull_Sinv A V p k N hp) hi hi
  exact .andI
    (positive_congr (qsub_congr (.eqRefl _) hCell.eqSymm) hS.andE₁)
    (.andI (canonical_congr hCell hS.andE₂.andE₁)
      (positive_congr hCell.eqSymm hS.andE₂.andE₂))

theorem base_to_adapted_integer_box {G A F U X B_A B_H d p k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hIso : Γ ⊢[PRAAx] same (pull G X N) (adaptedSplitForm G U p k N) N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (hPa : Γ ⊢[PRAAx] positive (cell A i i))
    (hCapA : Γ ⊢[PRAAx] positive (qsub (naturalPoint B_A) (cell A i i)))
    (hDiagH : Γ ⊢[PRAAx] cell (pull G U N) j j ≐ naturalPoint (natVal (cell (pull G U N) j j)))
    (hCapH : Γ ⊢[PRAAx] le (natVal (cell (pull G U N) j j)) B_H) :
    Γ ⊢[PRAAx]
      le (d * (zabs (numeratorOf (fstT (cell X i j))) * zabs (numeratorOf (fstT (cell X i j)))))
        (B_A * (p * p * B_H)) := by
  have hBound := coded_isometry_entry_bound_of_gram_inv hd hXcan hGsa hAgram hAG hIso hi hj
  have hCapG' := adapted_split_form_diag_cap (k := k) hp hj hDiagH hCapH
  exact int_box_of_diag_caps hIntX hPa hCapA hCapG'.andE₁ hBound

theorem adapted_to_base_integer_box {G A F U V X B_AU B_G d p c k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hIso : Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X N) G N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagAU : Γ ⊢[PRAAx]
      cell (pull A (adjoint V N N) N) i i ≐ naturalPoint (natVal (cell (pull A (adjoint V N N) N) i i)))
    (hCapAU : Γ ⊢[PRAAx] le (natVal (cell (pull A (adjoint V N N) N) i i)) B_AU)
    (hCapG : Γ ⊢[PRAAx] positive (qsub (naturalPoint B_G) (cell G j j))) :
    Γ ⊢[PRAAx]
      le (c * c * d * (zabs (numeratorOf (fstT (cell X i j))) * zabs (numeratorOf (fstT (cell X i j)))))
        ((p * p * B_AU) * B_G) := by
  have hBound := adapted_split_neighbor_isometry_bound hd hp hc hVU hGsa hAgram hAG hXcan hIso hi hj
  have hCapA' := adapted_split_inv_diag_cap (k := k) hp hi hDiagAU hCapAU
  exact int_box_of_diag_caps hIntX hCapA'.andE₂.andE₂ hCapA'.andE₁ hCapG hBound

theorem adapted_automorphism_integer_box {G A F U V X B_AU B_H d p c k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx] same (rightMap V U N N N) (matScale (naturalPoint c) (matId N) N N) N N)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hAuto : Γ ⊢[PRAAx] same (pull (adaptedSplitForm G U p k N) X N) (adaptedSplitForm G U p k N) N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagAU : Γ ⊢[PRAAx]
      cell (pull A (adjoint V N N) N) i i ≐ naturalPoint (natVal (cell (pull A (adjoint V N N) N) i i)))
    (hCapAU : Γ ⊢[PRAAx] le (natVal (cell (pull A (adjoint V N N) N) i i)) B_AU)
    (hDiagH : Γ ⊢[PRAAx] cell (pull G U N) j j ≐ naturalPoint (natVal (cell (pull G U N) j j)))
    (hCapH : Γ ⊢[PRAAx] le (natVal (cell (pull G U N) j j)) B_H) :
    Γ ⊢[PRAAx]
      le (c * c * d * (zabs (numeratorOf (fstT (cell X i j))) * zabs (numeratorOf (fstT (cell X i j)))))
        ((p * p * B_AU) * (p * p * B_H)) := by
  have hBound := adapted_split_neighbor_isometry_bound hd hp hc hVU hGsa hAgram hAG hXcan hAuto hi hj
  have hCapA' := adapted_split_inv_diag_cap (k := k) hp hi hDiagAU hCapAU
  have hCapG' := adapted_split_form_diag_cap (k := k) hp hj hDiagH hCapH
  exact int_box_of_diag_caps hIntX hCapA'.andE₂.andE₂ hCapA'.andE₁ hCapG'.andE₁ hBound

end AdaptedSplitNeighborBoxes

/-! ## Section 5: Tower Adapted Split Neighbors and Conductor Cancellation -/

section TowerAdaptedNeighbor

private theorem positive_det_of_scaled_inv_pos {G A d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hG : Γ ⊢[PRAAx] integerCells G N)
    (hA : Γ ⊢[PRAAx] integerCells A N)
    (hPosA : Γ ⊢[PRAAx] positive (scalarDet A N))
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] positive (scalarDet G N) := by
  let gPos := detPos G N
  let gNeg := detNeg G N
  let dA := detDisc A N
  have hdG := scalarDet_integer hG
  have hdA := scalarDet_nonneg_signed hA hPosA
  have hDetProd := (natural_signed (pw d N)).eqSymm.eqTrans
    ((scalarDet_matScale_id d N).eqSymm.eqTrans
      ((scalarDet_of_same _ _ N hAG).eqSymm.eqTrans
        ((scalarDet_rightMap A G N).eqTrans (qmul_congr hdA hdG))))
  have hMulSigned : Γ ⊢[PRAAx] signed (pw d N) zero ≐
      signed (dA * gPos + zero * gNeg) (dA * gNeg + zero * gPos) :=
    hDetProd.eqTrans (signed_mul dA zero gPos gNeg)
  have hBal : Γ ⊢[PRAAx] pw d N + (dA * gNeg + zero * gPos) ≐ (dA * gPos + zero * gNeg) + zero :=
    signed_balance hMulSigned
  have hEqNat : Γ ⊢[PRAAx] pw d N + gNeg * dA ≐ gPos * dA :=
    (by ipra_ring : Γ ⊢[PRAAx] pw d N + gNeg * dA ≐ pw d N + (dA * gNeg + zero * gPos)).eqTrans
      (hBal.eqTrans (by ipra_ring))
  refine .orE (le_total gPos gNeg) ?_ ?_
  · let Δ := le gPos gNeg :: Γ
    have hLeMul : Δ ⊢[PRAAx] le (gPos * dA) (gNeg * dA) :=
      mul_le_mul_right dA (Prf.hyp0 : Δ ⊢[PRAAx] le gPos gNeg)
    have hLeSum : Δ ⊢[PRAAx] le (pw d N + gNeg * dA) (gNeg * dA) :=
      le_congr hEqNat.wk.eqSymm (.eqRefl _) hLeMul
    let remPw := monus (pw d N) one
    have hPw : Δ ⊢[PRAAx] pw d N ≐ one + remPw := eq_add_of_le (one_le_pw hd N).wk
    have hEqLt : Δ ⊢[PRAAx] pw d N + gNeg * dA ≐ succ (gNeg * dA) + remPw :=
      (congrAdd hPw (.eqRefl _)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] (one + remPw) + gNeg * dA ≐ (gNeg * dA + one) + remPw).eqTrans
          (congrAdd (succ_eq_add_one _).eqSymm (.eqRefl _)))
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (le_of_eq_add hEqLt) hLeSum))
  · let Δ := le gNeg gPos :: Γ
    let k := monus gPos gNeg
    have hDiff : Δ ⊢[PRAAx] gPos + zero ≐ k + gNeg :=
      (add_zero _).eqTrans ((eq_add_of_le Prf.hyp0).eqTrans (add_comm _ _))
    have hNat : Δ ⊢[PRAAx] signed gPos gNeg ≐ naturalPoint k :=
      (signed_congr hDiff).eqTrans (natural_signed k).eqSymm
    exact positive_congr (hdG.wk.eqTrans hNat).eqSymm (positive_naturalPoint k)

theorem tower_lattice_det_positive (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    Γ ⊢[PRAAx] positive (scalarDet (towerLattice s e) N) := by
  intro q N
  let x0 := pairT s e
  have hAlpha : Γ ⊢[PRAAx] inst1 towerAlpha x0 ≐ succ (succ (succ s)) := by
    simp only [towerAlpha, inst1, PTm.subst_succ, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (congrSucc (congrSucc (fst_pair s e)))
  have hBeta : Γ ⊢[PRAAx] inst1 towerBeta x0 ≐ succ e := by
    simp only [towerBeta, inst1, PTm.subst_succ, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (snd_pair s e)
  have hCond : Γ ⊢[PRAAx] conductor (inst1 towerAlpha x0) (inst1 towerBeta x0) ≐ q := by
    refine Prf.eqTrans ?_ (tower_conductor s e).eqSymm
    ipra_congr (conductor (var 0) (var 1) : PTm 2) with [hAlpha, hBeta] using [subst_conductor]
  have hMod : Γ ⊢[PRAAx] iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0 ≐ q :=
    (power_product towerAlpha towerBeta x0).eqTrans hCond
  have hQ : Γ ⊢[PRAAx] le one q :=
    Common.one_le_mul _ _ (by ipra_le!)
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) (one_le_pw (by ipra_le!) e))
        (one_le_pw (by ipra_le!) s))
  have hb : Γ ⊢[PRAAx] le one (succ two * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0) :=
    Common.one_le_mul _ _ (by ipra_le!) (le_congr (.eqRefl one) hMod.eqSymm hQ)
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hPosA : Γ ⊢[PRAAx] positive (scalarDet (towerLatticeInv s e) N) :=
    positive_congr (scalarDet_of_same _ _ N hEx.andE₂.andE₂.andE₂.andE₂.andE₁).eqSymm
      (positive_scalarDet_gram _ _ N hb)
  exact positive_det_of_scaled_inv_pos hEx.andE₁ hEx.andE₂.andE₁ hEx.andE₂.andE₂.andE₁
    hPosA hEx.andE₂.andE₂.andE₂.andE₂.andE₂

theorem tower_adapted_neighbor_package (s e U V p c k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hUint : Γ ⊢[PRAAx] integerCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hForm : Γ ⊢[PRAAx]
      splitNeighborForm p k (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    let d := num 9239 * q
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let G' := adaptedSplitForm K U p k N
    let A' := adaptedSplitInv A V p k N
    Γ ⊢[PRAAx]
      integerCells G' N ⋏
      same (adjoint G' N N) G' N N ⋏
      same (rightMap A' G' N N N) (matScale (naturalPoint (c * c * d)) (matId N) N N) N N ⋏
      neg (scalarDet G' N ≐ qzero) := by
  intro q N d K A G' A'
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hIntG' := adaptedSplitForm_integerCells hp hEx.andE₂.andE₁ hUint hForm
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp1 hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂
  have hDetNz := adapted_split_neighbor_det_nonzero (k := k) hEx.andE₁ hp1 hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI hIntG' (.andI hInv.andE₁ (.andI hInv.andE₂.andE₂ hDetNz))

theorem tower_adapted_neighbor_discriminant_coprime (s e U V p c k r : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hr : Γ ⊢[PRAAx] prime r)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) r)
    (hCopC : Γ ⊢[PRAAx] neg (rem c r ≐ zero))
    (hUint : Γ ⊢[PRAAx] integerCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hVint : Γ ⊢[PRAAx] integerCells V (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let N := two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    Γ ⊢[PRAAx] neg (rem (detDisc (adaptedSplitForm (towerLattice s e) U p k N) N) r ≐ zero) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact adapted_split_neighbor_discriminant_coprime hp hk hr hEx.andE₂.andE₁ hUint hVint hVU
    (tower_lattice_det_positive s e) (ordinary_tower_discriminant_coprime_of_room s e r hr hRoom) hCopC

theorem tower_adapted_neighbor_definite (s e U V X p c k M i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        (rightMap (adaptedSplitForm (towerLattice s e) U p k
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        M (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact adapted_split_neighbor_definite hEx.andE₁ hp hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hXcan hi hj hZero

theorem tower_adapted_neighbor_automorphism_det_norm_one (s e U V X p c k : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let N := two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact adapted_split_neighbor_automorphism_det_norm_one hEx.andE₁ hp hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hAuto

theorem tower_adapted_neighbor_cm_hermitian_of_trace_family (s e U X p k : PTm n)
    (hIso : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (towerLattice s e)
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIsoΩ : Γ ⊢[PRAAx]
      same (pull (adaptedTracePartner (towerLattice s e) U p k
          (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (rightMap (towerLattice s e)
          (omegaMat (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let W := phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    let N := two * W
    let C := ordinaryCycForm towerAlpha towerBeta (pairT s e)
    let Y := rightMap (adaptedSplitBasis U p k N) X N N N
    let F0 := unrealify0 Y W
    let F1 := unrealify1 Y W
    Γ ⊢[PRAAx]
      same Y (codedRealify F0 F1 W) N N ⋏
      same (okPull0 C (matZero W W) F0 F1 W) C W W ⋏
      same (okPull1 C (matZero W W) F0 F1 W) (matZero W W) W W := by
  intro W N C Y F0 F1
  dsimp only [adaptedSplitForm] at hIso
  dsimp only [adaptedTracePartner] at hIsoΩ
  have hKEq := tower_lattice_eq_codedTraceForm (Γ := Γ) s e
  have hIsoY := chain (pull_congr (flip hKEq) (same_refl Y N N))
    (chain (compose (towerLattice s e) (adaptedSplitBasis U p k N) X N) hIso)
  have hIsoYΩ := chain (pull_congr (post (omegaMat W) N (flip hKEq)) (same_refl Y N N))
    (chain (compose (rightMap (towerLattice s e) (omegaMat W) N N N)
      (adaptedSplitBasis U p k N) X N) hIsoΩ)
  exact tower_cm_hermitian_of_trace_family s e C (matZero W W) Y
    (rightMap_canonical _ _ N N N) hIsoY hIsoYΩ

theorem tower_adapted_neighbor_automorphism_cm_hermitian (s e U V X p c k : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAutoΩ : Γ ⊢[PRAAx]
      same (pull (adaptedTracePartner (towerLattice s e) U p k
          (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedTracePartner (towerLattice s e) U p k
          (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let W := phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    let N := two * W
    let C := ordinaryCycForm towerAlpha towerBeta (pairT s e)
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    let Z := rightMap (rightMap B X N N N) BinvExact N N N
    let F0 := unrealify0 Z W
    let F1 := unrealify1 Z W
    let Ω' := adaptedOmega U V p k W c
    Γ ⊢[PRAAx]
      same (rightMap X Ω' N N N) (rightMap Ω' X N N N) N N ⋏
      same Z (codedRealify F0 F1 W) N N ⋏
      same (okPull0 C (matZero W W) F0 F1 W) C W W ⋏
      same (okPull1 C (matZero W W) F0 F1 W) (matZero W W) W W := by
  intro W N C B BinvExact Z F0 F1 Ω'
  let K := towerLattice s e
  dsimp only [adaptedSplitForm] at hAuto
  dsimp only [adaptedTracePartner] at hAutoΩ
  have hKcan := canonical_of_self_adjoint (tower_lattice_self_adjoint (Γ := Γ) s e)
  have hBinvB := adaptedSplitBasis_inv_mul_exact (k := k) hp hc hVU
  have hBBinv := adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU
  have hIsoZ := conjugate_pair_pull hKcan hBinvB hBBinv hAuto
  have hIsoZΩ := conjugate_pair_pull (rightMap_canonical K (omegaMat W) N N N) hBinvB hBBinv hAutoΩ
  have hCommZ := tower_commute_of_two_forms s e K Z (omegaMat W)
    (rightMap_canonical _ _ N N N) (omegaMat_canonical W) hIsoZ hIsoZΩ
  have hCommX := adapted_commute_of_base_commute
    (flip (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c)))
    hBinvB (same_refl Z N N) hCommZ
  have hKEq := tower_lattice_eq_codedTraceForm (Γ := Γ) s e
  have hCM := tower_cm_hermitian_of_trace_family s e C (matZero W W) Z
    (rightMap_canonical _ _ N N N)
    (chain (pull_congr (flip hKEq) (same_refl Z N N)) hIsoZ)
    (chain (pull_congr (post (omegaMat W) N (flip hKEq)) (same_refl Z N N)) hIsoZΩ)
  exact .andI hCommX hCM

theorem tower_to_adapted_neighbor_integer_box_raw (s e U X B_H p k i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hIso : Γ ⊢[PRAAx]
      same (pull (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedSplitForm (towerLattice s e) U p k (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hDiagH : Γ ⊢[PRAAx]
      cell (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j ≐
        naturalPoint (natVal (cell (pull (towerLattice s e) U
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j)))
    (hCapH : Γ ⊢[PRAAx]
      le (natVal (cell (pull (towerLattice s e) U
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j)) B_H) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let a := zabs (numeratorOf (fstT (cell X i j)))
    Γ ⊢[PRAAx] le (num 9239 * q * (a * a)) (num 147840 * (p * p * B_H)) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hABnd := tower_lattice_inv_diag_bound s e i hi
  exact base_to_adapted_integer_box hEx.andE₁ hp hXcan hIntX
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hIso hi hj
    (positive_congr hABnd.andE₁.eqSymm (positive_naturalPoint _))
    hABnd.andE₂.andE₁ hDiagH hCapH

theorem tower_to_adapted_neighbor_integer_box (s e U X B_H p k i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hIso : Γ ⊢[PRAAx]
      same (pull (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedSplitForm (towerLattice s e) U p k (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hDiagH : Γ ⊢[PRAAx]
      cell (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j ≐
        naturalPoint (natVal (cell (pull (towerLattice s e) U
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j)))
    (hCapH : Γ ⊢[PRAAx]
      le (natVal (cell (pull (towerLattice s e) U
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j))
        (B_H * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let a := zabs (numeratorOf (fstT (cell X i j)))
    Γ ⊢[PRAAx] le (num 9239 * (a * a)) (num 30720 * (p * p * B_H)) := by
  let M := num 3 * pw (num 3) e * pw two s
  let q := num 18480 * M
  let a := zabs (numeratorOf (fstT (cell X i j)))
  have hM : Γ ⊢[PRAAx] le one M :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) (one_le_pw (by ipra_le!) e))
      (one_le_pw (by ipra_le!) s)
  have hQ : Γ ⊢[PRAAx] le one q := Common.one_le_mul _ _ (by ipra_le!) hM
  have hPhi : Γ ⊢[PRAAx] phi q ≐ num 3840 * M := tower_totient s e
  have hRaw := tower_to_adapted_neighbor_integer_box_raw s e U X (B_H * phi q) p k i j
    hp hXcan hIntX hIso hi hj hDiagH hCapH
  have hLHS : Γ ⊢[PRAAx] num 9239 * q * (a * a) ≐ q * (num 9239 * (a * a)) := by ipra_ring
  have hRHS1 : Γ ⊢[PRAAx]
      num 147840 * (p * p * (B_H * phi q)) ≐ num 147840 * (p * p * (B_H * (num 3840 * M))) :=
    congrMul (.eqRefl (num 147840)) (congrMul (.eqRefl (p * p)) (congrMul (.eqRefl B_H) hPhi))
  have hRHS2 : Γ ⊢[PRAAx]
      num 147840 * (p * p * (B_H * (num 3840 * M))) ≐ q * (num 30720 * (p * p * B_H)) := by
    dsimp only [q, M]
    ipra_ring
  exact Common.mul_cancel_le hQ (le_congr hLHS (hRHS1.eqTrans hRHS2) hRaw)

theorem adapted_neighbor_to_tower_integer_box (s e U V X B_AU p c k i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hIso : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (towerLattice s e)
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hDiagAU : Γ ⊢[PRAAx]
      cell (pull (towerLatticeInv s e)
          (adjoint V (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) i i ≐
        naturalPoint (natVal (cell (pull (towerLatticeInv s e)
          (adjoint V (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) i i)))
    (hCapAU : Γ ⊢[PRAAx]
      le (natVal (cell (pull (towerLatticeInv s e)
          (adjoint V (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) i i)) B_AU) :
    let a := zabs (numeratorOf (fstT (cell X i j)))
    Γ ⊢[PRAAx] le (c * c * num 9239 * (a * a)) (num 960 * (p * p * B_AU)) := by
  let M := num 3 * pw (num 3) e * pw two s
  let q := num 18480 * M
  let a := zabs (numeratorOf (fstT (cell X i j)))
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hKBnd := tower_lattice_diag_bound s e j hj
  have hRaw := adapted_to_base_integer_box hEx.andE₁ hp hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hXcan hIntX hIso hi hj hDiagAU hCapAU hKBnd.andE₂.andE₁
  have hM : Γ ⊢[PRAAx] le one M :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) (one_le_pw (by ipra_le!) e))
      (one_le_pw (by ipra_le!) s)
  have hQ : Γ ⊢[PRAAx] le one q := Common.one_le_mul _ _ (by ipra_le!) hM
  have hPhi : Γ ⊢[PRAAx] phi q ≐ num 3840 * M := tower_totient s e
  have hLHS : Γ ⊢[PRAAx] c * c * (num 9239 * q) * (a * a) ≐ q * (c * c * num 9239 * (a * a)) := by
    ipra_ring
  have hRHS1 : Γ ⊢[PRAAx]
      (p * p * B_AU) * (num 4620 * phi q) ≐ (p * p * B_AU) * (num 4620 * (num 3840 * M)) :=
    congrMul (.eqRefl (p * p * B_AU)) (congrMul (.eqRefl (num 4620)) hPhi)
  have hRHS2 : Γ ⊢[PRAAx]
      (p * p * B_AU) * (num 4620 * (num 3840 * M)) ≐ q * (num 960 * (p * p * B_AU)) := by
    dsimp only [q, M]
    ipra_ring
  exact Common.mul_cancel_le hQ (le_congr hLHS (hRHS1.eqTrans hRHS2) hRaw)

end TowerAdaptedNeighbor

#print axioms isIntCell_of_mul_pow_isIntCell_and_qIntegral
#print axioms adapted_split_neighbor_integerCells
#print axioms adaptedSplitBasis_inv_mul
#print axioms adaptedSplitBasis_mul_inv
#print axioms adapted_split_neighbor_gram_inv
#print axioms adapted_split_neighbor_det_eq
#print axioms adapted_split_neighbor_automorphism_det_norm_one
#print axioms adapted_split_neighbor_discriminant_coprime
#print axioms adaptedOmega_quadratic
#print axioms adaptedTracePartner_eq_rightMap
#print axioms adapted_split_neighbor_to_base_cm_hermitian
#print axioms adapted_split_neighbor_automorphism_cm_hermitian
#print axioms tower_adapted_neighbor_package
#print axioms tower_adapted_neighbor_discriminant_coprime
#print axioms tower_adapted_neighbor_cm_hermitian_of_trace_family
#print axioms tower_adapted_neighbor_automorphism_cm_hermitian
#print axioms tower_to_adapted_neighbor_integer_box
#print axioms adapted_neighbor_to_tower_integer_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedAdaptedNeighbor
