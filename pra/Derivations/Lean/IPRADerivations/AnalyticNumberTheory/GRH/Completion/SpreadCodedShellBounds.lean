import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedSplitNeighborDeterminant

/-!
# Variable-Rank Coded Shell Bounds, Definiteness, and Isometry Boxes

Derives unconditional coded column Cauchy–Schwarz, sharp shell entry bounds,
positive definiteness, and explicit finite integer isometry/automorphism boxes for
variable-rank Hermitian lattices with Gram-factored scaled inverses, instantiated for
`generalLattice`, `towerLattice`, and their split neighbors `pull G (diagSplit ...) N`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open ComplexLogarithmRemainder
  (oneCode zeroCode scale code mul normSq normSq_code eval_re_code eval_im_code)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_zero positive_add positive_multiply
   positive_sum positiveTerms positive_term subst_positiveTerms
   positive_from_representation positive_embed natural_representation numerator)
open GaussianRationalConjugation
  (point point_congr point_canonical point_represents point_embed point_one subst_point)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianRationalFiniteSum
  (sum sum_multiply multiplyBody multiply_body_at)
open GaussianRationalHorner
  (qzero qadd qmul canonical canonical_congr canonical_unique qmul_canonical
   ofGaussian ofGaussian_canonical ofGaussian_represents represents represents_congr
   represents_rescale qmul_represents zero_represents subst_qzero subst_qadd subst_qmul)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalMetric
  (qsub qnegative qsub_represents qsub_canonical qnormSq qnormSq_represents)
open GaussianRationalNaturalScale
  (naturalPoint natural_point_represents natural_point_mul subst_naturalPoint)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision
  (qone qone_canonical qzero_canonical qmul_congr qsub_congr qadd_congr
   qmul_zero_left qmul_zero_right subst_qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right numerator_unique)
open GaussianRootAlgebra
  (equal equal_of_values equal_refl re_mul im_mul re_scale im_scale re_one im_one
   re_zero im_zero re_sub)
open GaussianScalarDeterminant (scalarCellsEqual)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant
  (recode recode_eq recode_canonical recode_represents)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open RationalGaussianEmbedding
  (embed embed_canonical embed_from_representation canonical_axis_roundtrip native)
open RationalNormalForm (denominator_positive positive_integer_cancel)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadCodedCyclotomicGramInverse
  (towerLattice towerAlpha towerBeta iterWidth iterModulus iterInvFrame iter_spec)
open SpreadCodedKroneckerDeterminant
  (kron isKron kron_isKron isKron_at integerCells isIntCell integerCells_at
   scalarCellsEqual_of_isKron gram_kron adjBlock adjBlock_gram adjPrimal
   subst_kron subst_integerCells)
open SpreadCodedLatticeGeometry
  (diagSplit diagSplit_at subst_diagSplit splitDiagEntry_eq splitDiagEntry_ne
   splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail splitDiagVal_congr_args
   diagSplit_canonical adjoint_diagSplit rightMap_diagSplit_left_at
   coded_isometry_zero_of_zero_diag recode_zero_of_positive_neg_norm)
open SpreadCodedMatrixAlgebra
  (matScale matId matScale_at matScale_congr canonicalCells canonical_at canonical_of_same
   rightMap_canonical same_refl adjoint_id rightMap_id_left rightMap_scale_left
   rightMap_scale_right matId_at canonical_of_self_adjoint subst_matId)
open SpreadCodedSplitNeighborDeterminant (tower_lattice_self_adjoint)
open SpreadCodedTowerHenselSeed
  (generalLattice generalLatticeInv towerLatticeInv general_lattice_inverse_pair
   qmul_naturalPoint_ofGaussian_oneCode point_naturalPoint point_ofGaussian_oneCode
   self_adjoint_congr_dim same_of_scalarCellsEqual same_congr_dim rightMap_scale_id_congr)
open SpreadMatrixTrace (same read chain flip pre post assoc reverse_product subst_same)
open SpreadNeighborOrdinaryConductor
  (bases exponents bases_guard conductor tower_conductor degree_totient power_product subst_conductor)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint adjoint_at gram subst_adjoint subst_gram)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Positive Helpers, Integer Boxes, and Column Cauchy–Schwarz -/

section ColumnCauchySchwarz

theorem norm_positive (q : PTm n) :
    Γ ⊢[PRAAx] positive (qmul (point q) q) := by
  have hd := raw_den_positive (Γ := Γ) q
  have hpos := positive_embed (qnormSq q)
    (GaussianRationalL1.nonnegative_of_representation _ _ _ (Common.one_le_mul _ _ hd hd)
      (qnormSq_represents q (rawGaussian q) (rawDen q) hd (raw_represents q)))
  exact positive_congr ((actual_squared_norm q).eqSymm.eqTrans (qmul_commutative q (point q))) hpos

theorem point_eq_of_positive {q : PTm n}
    (hq : Γ ⊢[PRAAx] canonical q)
    (hp : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] point q ≐ q := by
  have hax := canonical_axis_roundtrip q hq hp.andE₁
  exact (point_congr hax.eqSymm).eqTrans ((point_embed (fstT q)).eqTrans hax)

theorem positive_cancel_natural {d q : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hq : Γ ⊢[PRAAx] canonical q)
    (h : Γ ⊢[PRAAx] positive (qmul (naturalPoint d) q)) :
    Γ ⊢[PRAAx] positive q := by
  have hInvRep : Γ ⊢[PRAAx] represents (ofGaussian oneCode d) (native (ZT.ofNat one)) d := by
    refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (ofGaussian_represents oneCode d hd)
    apply equal_of_values
    · simp only [re_one, native, eval_re_code, ZT.toZ_ofNat, Q.mk_one, map_one]
    · simp only [im_one, native, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  have hInvPos := positive_from_representation (ofGaussian oneCode d) one d
    (ofGaussian_canonical oneCode d hd) hd hInvRep
  have hEq : Γ ⊢[PRAAx] qmul (ofGaussian oneCode d) (qmul (naturalPoint d) q) ≐ q :=
    (qmul_associative (ofGaussian oneCode d) (naturalPoint d) q).eqSymm.eqTrans
      ((qmul_congr
        ((qmul_commutative (ofGaussian oneCode d) (naturalPoint d)).eqTrans
          (qmul_naturalPoint_ofGaussian_oneCode hd))
        (.eqRefl q)).eqTrans
        ((qmul_commutative qone q).eqTrans (qmul_one_right q hq)))
  exact positive_congr hEq (positive_multiply _ _ hInvPos h)

theorem positive_cancel_left {x y : PTm n}
    (hx : Γ ⊢[PRAAx] canonical x)
    (hy : Γ ⊢[PRAAx] canonical y)
    (hpx : Γ ⊢[PRAAx] positive x)
    (hne : Γ ⊢[PRAAx] neg (x ≐ qzero))
    (hxy : Γ ⊢[PRAAx] positive (qmul x y)) :
    Γ ⊢[PRAAx] positive y := by
  let N := numerator (fstT x)
  let D := denominatorOf (fstT x)
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive (fstT x)
  have hRepX : Γ ⊢[PRAAx] represents x (native (ZT.ofNat N)) D :=
    represents_congr (canonical_axis_roundtrip x hx hpx.andE₁) (equal_refl _) (.eqRefl _)
      (embed_from_representation (fstT x) (ZT.ofNat N) D
        (natural_representation (fstT x) hpx.andE₂))
  have hN : Γ ⊢[PRAAx] le one N := by
    refine .orE (zero_or_succ N) ?_ ?_
    · have hZeroCode : ((N ≐ zero) :: Γ) ⊢[PRAAx] equal (native (ZT.ofNat N)) zeroCode := by
        apply equal_of_values
        · simp only [native, eval_re_code, re_zero, ZT.toZ_ofNat]
          exact (natEq Prf.hyp0).trans (by simp only [Q.mk_zero, map_zero])
        · simp only [native, eval_im_code, im_zero, ZT.toZ_ofNat, Q.mk_zero, map_zero]
      have hXZ := canonical_unique x qzero zeroCode D hx.wk qzero_canonical hD.wk
        (represents_congr (.eqRefl _) hZeroCode (.eqRefl _) hRepX.wk) (zero_represents D)
      exact .botE _ (.impE hne.wk hXZ)
    · exact le_of_eq_add (d := pred N) (Prf.hyp0.eqTrans (by ipra_ring))
  let invX := ofGaussian (scale D oneCode) N
  have hScaleNative : Γ ⊢[PRAAx] equal (scale D oneCode) (native (ZT.ofNat D)) := by
    apply equal_of_values
    · simp only [re_scale, re_one, native, eval_re_code, ZT.toZ_ofNat]; ring
    · simp only [im_scale, im_one, native, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring
  have hInvPos : Γ ⊢[PRAAx] positive invX :=
    positive_from_representation invX D N (ofGaussian_canonical _ _ hN) hN
      (represents_congr (.eqRefl invX) hScaleNative (.eqRefl N) (ofGaussian_represents _ _ hN))
  have hND : Γ ⊢[PRAAx] le one (N * D) := Common.one_le_mul _ _ hN hD
  have hProdRep : Γ ⊢[PRAAx] represents (qmul invX x) (scale (N * D) oneCode) (N * D) := by
    have hVal : Γ ⊢[PRAAx] equal (mul (scale D oneCode) (native (ZT.ofNat N))) (scale (N * D) oneCode) := by
      apply equal_of_values
      · simp only [re_mul, re_scale, re_one, im_scale, im_one, native, eval_re_code, eval_im_code,
          ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_mul, map_mul]; ring
      · simp only [im_mul, im_scale, re_scale, re_one, im_one, native, eval_re_code, eval_im_code,
          ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring
    exact represents_congr (.eqRefl _) hVal (.eqRefl _)
      (qmul_represents invX x (scale D oneCode) (native (ZT.ofNat N)) N D hN hD
        (ofGaussian_represents _ _ hN) hRepX)
  have hQoneRep : Γ ⊢[PRAAx] represents qone (scale (N * D) oneCode) (N * D) :=
    represents_congr (.eqRefl qone) (equal_refl _) (one_mul (N * D))
      (represents_rescale qone oneCode one (N * D) (ofGaussian_represents oneCode one (le_refl one)))
  have hInvMul : Γ ⊢[PRAAx] qmul invX x ≐ qone :=
    canonical_unique (qmul invX x) qone (scale (N * D) oneCode) (N * D)
      (qmul_canonical invX x) qone_canonical hND hProdRep hQoneRep
  have hEq : Γ ⊢[PRAAx] qmul invX (qmul x y) ≐ y :=
    (qmul_associative invX x y).eqSymm.eqTrans
      ((qmul_congr hInvMul (.eqRefl y)).eqTrans
        ((qmul_commutative qone y).eqTrans (qmul_one_right y hy)))
  exact positive_congr hEq (positive_multiply invX (qmul x y) hInvPos hxy)

def natVal (q : PTm n) : PTm n :=
  monus (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg

ipra_subst natVal [numeratorOf, ZT.subst, subst_fstT, PTm.subst_monus]

theorem intCell_eq_naturalPoint_of_positive {q : PTm n}
    (hi : Γ ⊢[PRAAx] isIntCell q)
    (hp : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] q ≐ naturalPoint (natVal q) := by
  have hcan : Γ ⊢[PRAAx] canonical q := canonical_congr hi.andE₂ (embed_canonical (fstT q))
  have hNatRep := natural_representation (fstT q) hp.andE₂
  have hOneRep : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT q) (ZT.ofNat (natVal q)) one :=
    GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.derive rfl) hi.andE₁ hNatRep
  have hRepQ : Γ ⊢[PRAAx] represents q (native (ZT.ofNat (natVal q))) one :=
    represents_congr hi.andE₂.eqSymm (equal_refl _) (.eqRefl one)
      (embed_from_representation (fstT q) (ZT.ofNat (natVal q)) one hOneRep)
  have hNatPtRep : Γ ⊢[PRAAx] represents (naturalPoint (natVal q)) (native (ZT.ofNat (natVal q))) one := by
    refine represents_congr (.eqRefl _) ?_ (.eqRefl one) (natural_point_represents (natVal q))
    apply equal_of_values
    · simp only [re_scale, re_one, native, eval_re_code, ZT.toZ_ofNat]; ring
    · simp only [im_scale, im_one, native, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring
  exact canonical_unique q (naturalPoint (natVal q)) (native (ZT.ofNat (natVal q))) one
    hcan (ofGaussian_canonical _ _ (le_refl one)) (le_refl one) hRepQ hNatPtRep

private theorem zabs_mul_self (a : ZT n) :
    Γ ⊢[PRAAx] normSq (native a) ≐ zabs a * zabs a := by
  refine .orE (le_total a.pos a.neg) ?_ ?_
  · have he := natEq (eq_add_of_le (Γ := le a.pos a.neg :: Γ) Prf.hyp0)
    have hz := natEq (Prf.hyp0 : (le a.pos a.neg :: Γ) ⊢[PRAAx] monus a.pos a.neg ≐ zero)
    apply deriveNat
    rw [native, normSq_code]
    have h0 : ZT.toZ (le a.pos a.neg :: Γ) (ZT.ofNat zero) = 0 := by simp [ZT.toZ_ofNat]
    rw [h0]
    simp only [ZT.toZ, zabs, Probability.Variance.ad, Q.mk_mul, Q.mk_add, Q.mk_zero,
      map_mul, map_add, map_zero] at he hz ⊢
    linear_combination (Groth.ι (Q.mk _ a.neg) - Groth.ι (Q.mk _ a.pos) +
      Groth.ι (Q.mk _ (monus a.neg a.pos))) * he -
      (Groth.ι (Q.mk _ (monus a.pos a.neg)) + 2 * Groth.ι (Q.mk _ (monus a.neg a.pos))) * hz
  · have he := natEq (eq_add_of_le (Γ := le a.neg a.pos :: Γ) Prf.hyp0)
    have hz := natEq (Prf.hyp0 : (le a.neg a.pos :: Γ) ⊢[PRAAx] monus a.neg a.pos ≐ zero)
    apply deriveNat
    rw [native, normSq_code]
    have h0 : ZT.toZ (le a.neg a.pos :: Γ) (ZT.ofNat zero) = 0 := by simp [ZT.toZ_ofNat]
    rw [h0]
    simp only [ZT.toZ, zabs, Probability.Variance.ad, Q.mk_mul, Q.mk_add, Q.mk_zero,
      map_mul, map_add, map_zero] at he hz ⊢
    linear_combination (Groth.ι (Q.mk _ a.pos) - Groth.ι (Q.mk _ a.neg) +
      Groth.ι (Q.mk _ (monus a.pos a.neg))) * he -
      (Groth.ι (Q.mk _ (monus a.neg a.pos)) + 2 * Groth.ι (Q.mk _ (monus a.pos a.neg))) * hz

theorem box_of_positive_sub_represents {B d q g E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] represents q g E)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint B) (qmul (naturalPoint d) (qmul (point q) q)))) :
    Γ ⊢[PRAAx] le (d * normSq g) (B * (E * E)) := by
  have hEE : Γ ⊢[PRAAx] le one (E * E) := Common.one_le_mul _ _ hE hE
  have hNormRep : Γ ⊢[PRAAx] represents (qmul (point q) q) (native (ZT.ofNat (normSq g))) (E * E) :=
    represents_congr ((actual_squared_norm q).eqSymm.eqTrans (qmul_commutative q (point q)))
      (equal_refl _) (.eqRefl (E * E))
      (embed_from_representation (qnormSq q) (ZT.ofNat (normSq g)) (E * E)
        (qnormSq_represents q g E hE hq))
  have hProdRep : Γ ⊢[PRAAx]
      represents (qmul (naturalPoint d) (qmul (point q) q)) (native (ZT.ofNat (d * normSq g))) (E * E) := by
    have hVal : Γ ⊢[PRAAx]
        equal (mul (scale d oneCode) (native (ZT.ofNat (normSq g)))) (native (ZT.ofNat (d * normSq g))) := by
      apply equal_of_values
      · simp only [re_mul, re_scale, re_one, im_scale, im_one, native, eval_re_code, eval_im_code,
          ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_mul, map_mul]; ring
      · simp only [im_mul, im_scale, re_scale, re_one, im_one, native, eval_re_code, eval_im_code,
          ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring
    exact represents_congr (.eqRefl _) hVal (one_mul (E * E))
      (qmul_represents (naturalPoint d) (qmul (point q) q) (scale d oneCode) (native (ZT.ofNat (normSq g)))
        one (E * E) (le_refl one) hEE (natural_point_represents d) hNormRep)
  have hBRep : Γ ⊢[PRAAx] represents (naturalPoint B) (native (ZT.ofNat (B * (E * E)))) (E * E) := by
    have hVal : Γ ⊢[PRAAx]
        equal (scale (E * E) (scale B oneCode)) (native (ZT.ofNat (B * (E * E)))) := by
      apply equal_of_values
      · simp only [re_scale, re_one, native, eval_re_code, ZT.toZ_ofNat, Q.mk_mul, map_mul]; ring
      · simp only [im_scale, im_one, native, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring
    exact represents_congr (.eqRefl _) hVal (one_mul (E * E))
      (represents_rescale (naturalPoint B) (scale B oneCode) one (E * E) (natural_point_represents B))
  let u := qsub (naturalPoint B) (qmul (naturalPoint d) (qmul (point q) q))
  have hURep := qsub_represents (naturalPoint B) (qmul (naturalPoint d) (qmul (point q) q))
    (native (ZT.ofNat (B * (E * E)))) (native (ZT.ofNat (d * normSq g))) (E * E) hEE hBRep hProdRep
  have hNatRep := natural_representation (fstT u) h.andE₂
  let D := denominatorOf (fstT u)
  let k := numerator (fstT u)
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive (fstT u)
  have hNumEq : Γ ⊢[PRAAx] ZT.eq (numeratorOf (fstT u)) (ZT.ofNat k) :=
    positive_integer_cancel D _ _ hD (ZT.derive (by
      have e := ZT.toZ_eq hNatRep
      simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e ⊢
      exact e.symm))
  have hNatBal : Γ ⊢[PRAAx] D * (d * normSq g) + k * (E * E) ≐ D * (B * (E * E)) := by
    have e1 := ZT.toZ_eq hURep.andE₁
    have e2 := ZT.toZ_eq hNumEq
    apply deriveNat
    simp only [re_sub, native, eval_re_code, ZT.toZ_mul, ZT.toZ_ofNat,
      Q.mk_add, Q.mk_mul, map_add, map_mul] at e1 e2 ⊢
    linear_combination -e1 - (Groth.ι (Q.mk Γ E) * Groth.ι (Q.mk Γ E)) * e2
  exact Common.mul_cancel_le hD (le_of_eq_add hNatBal.eqSymm)

theorem int_box_of_positive_sub {B d q : PTm n}
    (hi : Γ ⊢[PRAAx] isIntCell q)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint B) (qmul (naturalPoint d) (qmul (point q) q)))) :
    Γ ⊢[PRAAx] le (d * (zabs (numeratorOf (fstT q)) * zabs (numeratorOf (fstT q)))) B := by
  have hSc : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT q) (numeratorOf (fstT q)) one :=
    GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.derive rfl) hi.andE₁ (represents_self (fstT q))
  have hRep : Γ ⊢[PRAAx] represents q (native (numeratorOf (fstT q))) one :=
    represents_congr hi.andE₂.eqSymm (equal_refl _) (.eqRefl one)
      (embed_from_representation (fstT q) (numeratorOf (fstT q)) one hSc)
  have hBox := box_of_positive_sub_represents (le_refl one) hRep h
  exact le_congr (congrMul (.eqRefl d) (zabs_mul_self (numeratorOf (fstT q))))
    ((congrMul (.eqRefl B) (one_mul one)).eqTrans (Common.mul_one_right B)) hBox

private theorem dot_conj_term (u v : PTm n) :
    Γ ⊢[PRAAx] qmul (point v) u ≐ point (qmul (point u) v) := by
  ipra_gauss_eq

private theorem dot_conj_eq (F Y b N M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx]
      cell (rightMap (adjoint Y b M) F M b N) j i ≐
        point (cell (rightMap (adjoint F b N) Y N b M) i j) := by
  refine (right_map_cell (adjoint Y b M) F M b N j i hj hi).eqTrans
    ((Prf.eqTrans ?_ (point_sum scalarBody b (scalarData (adjoint F b N) Y i j)).eqSymm).eqTrans
      (point_congr (right_map_cell (adjoint F b N) Y N b M i j hi hj)).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ b _ _ ?_
  ipra_enter [hr] with [hi, hj] using [subst_scalarData, subst_adjoint]
  rw [point_body_at]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (adjoint_at _ _ _ _ _ hr hj) (.eqRefl _)).eqTrans
      ((dot_conj_term _ _).eqTrans (point_congr
        ((qmul_congr (adjoint_at _ _ _ _ _ hr hi).eqSymm (.eqRefl _)).eqTrans
          (scalar_body_at _ _ _ _ _).eqSymm))))

theorem gram_diag_positive (F b N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] positive (cell (rightMap (adjoint F b N) F N b N) i i) := by
  refine positive_congr (right_map_cell (adjoint F b N) F N b N i i hi hi).eqSymm
    (positive_sum scalarBody b _ ?_)
  unfold positiveTerms
  ipra_enter [hr] with [hi] using [subst_scalarData, subst_adjoint]
  exact positive_congr
    ((qmul_congr (adjoint_at _ _ _ _ _ hr hi).eqSymm (.eqRefl _)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)
    (norm_positive _)

private theorem cs_pointwise (t s u v : PTm n) :
    Γ ⊢[PRAAx]
      qmul (point (qsub (qmul t u) (qmul s v))) (qsub (qmul t u) (qmul s v)) ≐
        qadd
          (qadd (qmul (qmul (point t) t) (qmul (point u) u))
                (qmul (qmul (point s) s) (qmul (point v) v)))
          (qadd (qmul (qnegative (qmul (point t) s)) (qmul (point u) v))
                (qmul (qnegative (qmul (point s) t)) (qmul (point v) u))) := by
  ipra_gauss_eq

private theorem cs_collect (e f p : PTm n) (he : Γ ⊢[PRAAx] point e ≐ e) :
    Γ ⊢[PRAAx]
      qadd
        (qadd (qmul (qmul (point p) p) e) (qmul (qmul (point e) e) f))
        (qadd (qmul (qnegative (qmul (point p) e)) p) (qmul (qnegative (qmul (point e) p)) (point p))) ≐
        qmul e (qsub (qmul e f) (qmul (point p) p)) := by
  ipra_gauss_eq with [he]

private def csT (z : PTm n) : PTm n := fstT (fstT z)
private def csS (z : PTm n) : PTm n := sndT (fstT z)
private def csF (z : PTm n) : PTm n := fstT (fstT (sndT z))
private def csY (z : PTm n) : PTm n := sndT (fstT (sndT z))
private def csI (z : PTm n) : PTm n := fstT (sndT (sndT z))
private def csJ (z : PTm n) : PTm n := sndT (sndT (sndT z))
private def csU (r z : PTm n) : PTm n := cell (csF z) r (csI z)
private def csV (r z : PTm n) : PTm n := cell (csY z) r (csJ z)

ipra_subst csT
ipra_subst csS
ipra_subst csF
ipra_subst csY
ipra_subst csI
ipra_subst csJ
ipra_subst csU
ipra_subst csV

private def csB1 : PTm 2 :=
  qmul (qmul (point (csT (var 1))) (csT (var 1)))
    (qmul (point (csU (var 0) (var 1))) (csU (var 0) (var 1)))

private def csB2 : PTm 2 :=
  qmul (qmul (point (csS (var 1))) (csS (var 1)))
    (qmul (point (csV (var 0) (var 1))) (csV (var 0) (var 1)))

private def csB3 : PTm 2 :=
  qmul (qnegative (qmul (point (csT (var 1))) (csS (var 1))))
    (qmul (point (csU (var 0) (var 1))) (csV (var 0) (var 1)))

private def csB4 : PTm 2 :=
  qmul (qnegative (qmul (point (csS (var 1))) (csT (var 1))))
    (qmul (point (csV (var 0) (var 1))) (csU (var 0) (var 1)))

private theorem cs_param_at (t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    (Γ ⊢[PRAAx] csT z ≐ t) ∧ (Γ ⊢[PRAAx] csS z ≐ s) ∧
    (Γ ⊢[PRAAx] csF z ≐ F) ∧ (Γ ⊢[PRAAx] csY z ≐ Y) ∧
    (Γ ⊢[PRAAx] csI z ≐ i) ∧ (Γ ⊢[PRAAx] csJ z ≐ j) := by
  intro z
  have h1 := fst_pair (Γ := Γ) (pairT t s) (pairT (pairT F Y) (pairT i j))
  have h2 := snd_pair (Γ := Γ) (pairT t s) (pairT (pairT F Y) (pairT i j))
  have hFY := (congrFst h2).eqTrans (fst_pair (pairT F Y) (pairT i j))
  have hIJ := (congrSnd h2).eqTrans (snd_pair (pairT F Y) (pairT i j))
  refine ⟨(congrFst h1).eqTrans (fst_pair t s), (congrSnd h1).eqTrans (snd_pair t s),
    (congrFst hFY).eqTrans (fst_pair F Y),
    (congrSnd hFY).eqTrans (snd_pair F Y),
    (congrFst hIJ).eqTrans (fst_pair i j),
    (congrSnd hIJ).eqTrans (snd_pair i j)⟩

private theorem cs_b1_at (r t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    Γ ⊢[PRAAx] inst2 csB1 r z ≐ qmul (qmul (point t) t) (qmul (point (cell F r i)) (cell F r i)) := by
  intro z
  obtain ⟨ht, _, hF, _, hi, _⟩ := cs_param_at (Γ := Γ) t s F Y i j
  simp only [csB1, inst2, subst_qmul, subst_point, subst_csT, subst_csU,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr (qmul_congr (point_congr ht) ht)
    (qmul_congr (point_congr (cell_congr hF (.eqRefl r) hi)) (cell_congr hF (.eqRefl r) hi))

private theorem cs_b2_at (r t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    Γ ⊢[PRAAx] inst2 csB2 r z ≐ qmul (qmul (point s) s) (qmul (point (cell Y r j)) (cell Y r j)) := by
  intro z
  obtain ⟨_, hs, _, hY, _, hj⟩ := cs_param_at (Γ := Γ) t s F Y i j
  simp only [csB2, inst2, subst_qmul, subst_point, subst_csS, subst_csV,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr (qmul_congr (point_congr hs) hs)
    (qmul_congr (point_congr (cell_congr hY (.eqRefl r) hj)) (cell_congr hY (.eqRefl r) hj))

private theorem cs_b3_at (r t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    Γ ⊢[PRAAx] inst2 csB3 r z ≐
      qmul (qnegative (qmul (point t) s)) (qmul (point (cell F r i)) (cell Y r j)) := by
  intro z
  obtain ⟨ht, hs, hF, hY, hi, hj⟩ := cs_param_at (Γ := Γ) t s F Y i j
  simp only [csB3, inst2, subst_qmul, subst_point, GaussianRationalMetric.subst_qnegative,
    subst_csT, subst_csS, subst_csU, subst_csV,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine qmul_congr ?_
    (qmul_congr (point_congr (cell_congr hF (.eqRefl r) hi)) (cell_congr hY (.eqRefl r) hj))
  ipra_congr (qnegative (qmul (point (var 0)) (var 1)) : PTm 2) with [ht, hs]
    using [GaussianRationalMetric.subst_qnegative, subst_qmul, subst_point]

private theorem cs_b4_at (r t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    Γ ⊢[PRAAx] inst2 csB4 r z ≐
      qmul (qnegative (qmul (point s) t)) (qmul (point (cell Y r j)) (cell F r i)) := by
  intro z
  obtain ⟨ht, hs, hF, hY, hi, hj⟩ := cs_param_at (Γ := Γ) t s F Y i j
  simp only [csB4, inst2, subst_qmul, subst_point, GaussianRationalMetric.subst_qnegative,
    subst_csT, subst_csS, subst_csU, subst_csV,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine qmul_congr ?_
    (qmul_congr (point_congr (cell_congr hY (.eqRefl r) hj)) (cell_congr hF (.eqRefl r) hi))
  ipra_congr (qnegative (qmul (point (var 0)) (var 1)) : PTm 2) with [hs, ht]
    using [GaussianRationalMetric.subst_qnegative, subst_qmul, subst_point]

private theorem column_cauchy_schwarz_weighted (t s F Y b N M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    let EF := cell (rightMap (adjoint F b N) F N b N) i i
    let EY := cell (rightMap (adjoint Y b M) Y M b M) j j
    let P := cell (rightMap (adjoint F b N) Y N b M) i j
    Γ ⊢[PRAAx] positive
      (qadd (qadd (qmul (qmul (point t) t) EF) (qmul (qmul (point s) s) EY))
        (qadd (qmul (qnegative (qmul (point t) s)) P)
              (qmul (qnegative (qmul (point s) t)) (point P)))) := by
  intro EF EY P
  let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
  have hSumPos : Γ ⊢[PRAAx]
      positive (sum (GaussianRationalFiniteSum.addBody
        (GaussianRationalFiniteSum.addBody csB1 csB2)
        (GaussianRationalFiniteSum.addBody csB3 csB4)) b z) := by
    refine positive_sum _ b z ?_
    unfold positiveTerms
    ipra_enter [hr] using [z]
    refine positive_congr (Prf.eqSymm ?_)
      (norm_positive (qsub (qmul (Syn.shift t) (cell (Syn.shift F) (var 0) (Syn.shift i)))
        (qmul (Syn.shift s) (cell (Syn.shift Y) (var 0) (Syn.shift j)))))
    exact (qadd_congr
      (qadd_congr (cs_b1_at (var 0 : PTm (n + 1)) (Syn.shift t) (Syn.shift s) (Syn.shift F)
          (Syn.shift Y) (Syn.shift i) (Syn.shift j))
        (cs_b2_at (var 0 : PTm (n + 1)) (Syn.shift t) (Syn.shift s) (Syn.shift F)
          (Syn.shift Y) (Syn.shift i) (Syn.shift j)))
      (qadd_congr (cs_b3_at (var 0 : PTm (n + 1)) (Syn.shift t) (Syn.shift s) (Syn.shift F)
          (Syn.shift Y) (Syn.shift i) (Syn.shift j))
        (cs_b4_at (var 0 : PTm (n + 1)) (Syn.shift t) (Syn.shift s) (Syn.shift F)
          (Syn.shift Y) (Syn.shift i) (Syn.shift j)))).eqTrans
      (cs_pointwise (Syn.shift t) (Syn.shift s) (cell (Syn.shift F) (var 0) (Syn.shift i))
        (cell (Syn.shift Y) (var 0) (Syn.shift j))).eqSymm
  have hExpand : Γ ⊢[PRAAx]
      sum (GaussianRationalFiniteSum.addBody
        (GaussianRationalFiniteSum.addBody csB1 csB2)
        (GaussianRationalFiniteSum.addBody csB3 csB4)) b z ≐
        qadd (qadd (sum csB1 b z) (sum csB2 b z)) (qadd (sum csB3 b z) (sum csB4 b z)) :=
    (GaussianRationalFiniteSum.sum_add
      (GaussianRationalFiniteSum.addBody csB1 csB2)
      (GaussianRationalFiniteSum.addBody csB3 csB4) b z).eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_add csB1 csB2 b z)
        (GaussianRationalFiniteSum.sum_add csB3 csB4 b z))
  have hS1 : Γ ⊢[PRAAx] sum csB1 b z ≐ qmul (qmul (point t) t) EF := by
    refine (GaussianRationalFiniteSum.sum_congr_bounded csB1 (multiplyBody scalarBody) b z
        (pairT (qmul (point t) t) (scalarData (adjoint F b N) F i i)) ?_).eqTrans
      ((sum_multiply scalarBody (qmul (point t) t) b _).eqTrans
        (qmul_congr (.eqRefl _) (right_map_cell (adjoint F b N) F N b N i i hi hi).eqSymm))
    ipra_enter [hr] with [hi] using [z, subst_pairT, subst_scalarData, subst_adjoint, subst_point, subst_qmul]
    exact (cs_b1_at (var 0 : PTm (n + 1)) _ _ _ _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) ((qmul_congr (adjoint_at _ _ _ _ _ hr hi).eqSymm (.eqRefl _)).eqTrans
        (scalar_body_at _ _ _ _ _).eqSymm)).eqTrans (multiply_body_at scalarBody _ _ _).eqSymm)
  have hS2 : Γ ⊢[PRAAx] sum csB2 b z ≐ qmul (qmul (point s) s) EY := by
    refine (GaussianRationalFiniteSum.sum_congr_bounded csB2 (multiplyBody scalarBody) b z
        (pairT (qmul (point s) s) (scalarData (adjoint Y b M) Y j j)) ?_).eqTrans
      ((sum_multiply scalarBody (qmul (point s) s) b _).eqTrans
        (qmul_congr (.eqRefl _) (right_map_cell (adjoint Y b M) Y M b M j j hj hj).eqSymm))
    ipra_enter [hr] with [hj] using [z, subst_pairT, subst_scalarData, subst_adjoint, subst_point, subst_qmul]
    exact (cs_b2_at (var 0 : PTm (n + 1)) _ _ _ _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) ((qmul_congr (adjoint_at _ _ _ _ _ hr hj).eqSymm (.eqRefl _)).eqTrans
        (scalar_body_at _ _ _ _ _).eqSymm)).eqTrans (multiply_body_at scalarBody _ _ _).eqSymm)
  have hS3 : Γ ⊢[PRAAx] sum csB3 b z ≐ qmul (qnegative (qmul (point t) s)) P := by
    refine (GaussianRationalFiniteSum.sum_congr_bounded csB3 (multiplyBody scalarBody) b z
        (pairT (qnegative (qmul (point t) s)) (scalarData (adjoint F b N) Y i j)) ?_).eqTrans
      ((sum_multiply scalarBody (qnegative (qmul (point t) s)) b _).eqTrans
        (qmul_congr (.eqRefl _) (right_map_cell (adjoint F b N) Y N b M i j hi hj).eqSymm))
    ipra_enter [hr] with [hi] using [z, subst_pairT, subst_scalarData, subst_adjoint, subst_point, subst_qmul,
      GaussianRationalMetric.subst_qnegative]
    exact (cs_b3_at (var 0 : PTm (n + 1)) _ _ _ _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) ((qmul_congr (adjoint_at _ _ _ _ _ hr hi).eqSymm (.eqRefl _)).eqTrans
        (scalar_body_at _ _ _ _ _).eqSymm)).eqTrans (multiply_body_at scalarBody _ _ _).eqSymm)
  have hS4 : Γ ⊢[PRAAx] sum csB4 b z ≐ qmul (qnegative (qmul (point s) t)) (point P) := by
    refine (GaussianRationalFiniteSum.sum_congr_bounded csB4 (multiplyBody scalarBody) b z
        (pairT (qnegative (qmul (point s) t)) (scalarData (adjoint Y b M) F j i)) ?_).eqTrans
      ((sum_multiply scalarBody (qnegative (qmul (point s) t)) b _).eqTrans
        (qmul_congr (.eqRefl _)
          ((right_map_cell (adjoint Y b M) F M b N j i hj hi).eqSymm.eqTrans
            (dot_conj_eq F Y b N M i j hi hj))))
    ipra_enter [hr] with [hj] using [z, subst_pairT, subst_scalarData, subst_adjoint, subst_point, subst_qmul,
      GaussianRationalMetric.subst_qnegative]
    exact (cs_b4_at (var 0 : PTm (n + 1)) _ _ _ _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) ((qmul_congr (adjoint_at _ _ _ _ _ hr hj).eqSymm (.eqRefl _)).eqTrans
        (scalar_body_at _ _ _ _ _).eqSymm)).eqTrans (multiply_body_at scalarBody _ _ _).eqSymm)
  exact positive_congr (hExpand.eqTrans (qadd_congr (qadd_congr hS1 hS2) (qadd_congr hS3 hS4))) hSumPos

private theorem point_eq_zero_of_recode_zero {q : PTm n}
    (h : Γ ⊢[PRAAx] recode q ≐ qzero) :
    Γ ⊢[PRAAx] point q ≐ qzero := by
  have hRawZero : Γ ⊢[PRAAx] equal (rawGaussian q) zeroCode :=
    numerator_unique qzero (rawGaussian q) zeroCode (rawDen q)
      (represents_congr h (equal_refl _) (.eqRefl _) (recode_represents q))
      (zero_represents (rawDen q))
  have hPtZero : Γ ⊢[PRAAx] equal (GaussianRationalReciprocal.conjugate (rawGaussian q)) zeroCode := by
    apply equal_of_values
    · simp only [GaussianRationalReciprocal.re_conjugate]
      exact (GaussianRootAlgebra.equal_re hRawZero).trans
        (by simp only [re_zero])
    · simp only [GaussianRationalReciprocal.im_conjugate]
      have e := GaussianRootAlgebra.equal_im hRawZero
      simp only [im_zero] at e ⊢
      linear_combination -e
  exact canonical_unique (point q) qzero zeroCode (rawDen q) (point_canonical q) qzero_canonical
    (raw_den_positive q)
    (represents_congr (.eqRefl _) hPtZero (.eqRefl _)
      (point_represents q (rawGaussian q) (rawDen q) (raw_den_positive q) (raw_represents q)))
    (zero_represents (rawDen q))

theorem column_cauchy_schwarz (F Y b N M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] positive
      (qsub
        (qmul (cell (rightMap (adjoint F b N) F N b N) i i)
              (cell (rightMap (adjoint Y b M) Y M b M) j j))
        (qmul (point (cell (rightMap (adjoint F b N) Y N b M) i j))
              (cell (rightMap (adjoint F b N) Y N b M) i j))) := by
  let EF := cell (rightMap (adjoint F b N) F N b N) i i
  let EY := cell (rightMap (adjoint Y b M) Y M b M) j j
  let P := cell (rightMap (adjoint F b N) Y N b M) i j
  have hEFpos := gram_diag_positive F b N i hi
  have hEFcan : Γ ⊢[PRAAx] canonical EF := by
    have hr := right_map_cell (adjoint F b N) F N b N i i hi hi
    exact canonical_congr hr (GaussianRationalFiniteSum.sum_canonical _ _ _)
  have hEYcan : Γ ⊢[PRAAx] canonical EY := by
    have hr := right_map_cell (adjoint Y b M) Y M b M j j hj hj
    exact canonical_congr hr (GaussianRationalFiniteSum.sum_canonical _ _ _)
  have hPcan : Γ ⊢[PRAAx] canonical P := by
    have hr := right_map_cell (adjoint F b N) Y N b M i j hi hj
    exact canonical_congr hr (GaussianRationalFiniteSum.sum_canonical _ _ _)
  have hEFre := point_eq_of_positive hEFcan hEFpos
  have hWeighted := positive_congr (cs_collect EF EY P hEFre)
    (column_cauchy_schwarz_weighted P EF F Y b N M i j hi hj)
  refine .orE (eq_or_ne EF qzero) ?_ ?_
  · have hPzero : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] P ≐ qzero := by
      have hi' : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] lt i N := hi.wk
      have hj' : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] lt j M := hj.wk
      have hEFz : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] EF ≐ qzero := Prf.hyp0
      have hSum := right_map_cell (adjoint F b N) Y N b M i j hi' hj'
      have hMulZero : ((EF ≐ qzero) :: Γ) ⊢[PRAAx]
          sum scalarBody b (scalarData (adjoint F b N) Y i j) ≐
            qmul qzero (sum scalarBody b (scalarData (adjoint F b N) Y i j)) := by
        refine (GaussianRationalFiniteSum.sum_congr_bounded scalarBody (multiplyBody scalarBody) b
            (scalarData (adjoint F b N) Y i j)
            (pairT qzero (scalarData (adjoint F b N) Y i j)) ?_).eqTrans
          (sum_multiply scalarBody qzero b _)
        ipra_enter [hr] with [hi', hj', hEFz] using
          [EF, subst_scalarData, subst_adjoint, subst_pairT, subst_qzero, subst_rightMap, subst_cell]
        have hFzero := coded_isometry_zero_of_zero_diag hEFz hr hi'
        have hPtZero := point_eq_zero_of_recode_zero hFzero
        have hTermZero :=
          (qmul_congr ((adjoint_at _ _ _ _ _ hr hi').eqTrans hPtZero)
            (.eqRefl (cell (Syn.shift Y) (var 0) (Syn.shift j)))).eqTrans
            (qmul_zero_left _)
        exact (scalar_body_at _ _ _ _ _).eqTrans
          (hTermZero.eqTrans ((qmul_zero_left _).eqSymm.eqTrans
            ((qmul_congr (.eqRefl qzero) (scalar_body_at _ _ _ _ _).eqSymm).eqTrans
              (multiply_body_at scalarBody qzero _ _).eqSymm)))
      exact hSum.eqTrans (hMulZero.eqTrans (qmul_zero_left _))
    have hSubZero : ((EF ≐ qzero) :: Γ) ⊢[PRAAx]
        qsub (qmul EF EY) (qmul (point P) P) ≐ qzero := by
      have hE : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] EF ≐ qzero := Prf.hyp0
      have hQ := hPzero
      ipra_gauss_eq with [hE, hQ]
    exact positive_congr hSubZero.eqSymm positive_zero
  · exact positive_cancel_left hEFcan.wk (qsub_canonical _ _) hEFpos.wk Prf.hyp0 hWeighted.wk

end ColumnCauchySchwarz

/-! ## Section 2: General Variable-Rank Shell Bounds, Definiteness, and Integer Boxes -/

section GeneralCodedShellBounds

private theorem cs_scale_factor (d x y z : PTm n) :
    Γ ⊢[PRAAx]
      qsub (qmul x (qmul (naturalPoint d) y))
           (qmul (point (qmul (naturalPoint d) z)) (qmul (naturalPoint d) z)) ≐
        qmul (naturalPoint d) (qsub (qmul x y) (qmul (naturalPoint d) (qmul (point z) z))) := by
  have hd := point_naturalPoint (Γ := Γ) d
  ipra_gauss_eq with [hd]

private theorem cs_zero_factor (d x y z : PTm n) (hy : Γ ⊢[PRAAx] y ≐ qzero) :
    Γ ⊢[PRAAx]
      qsub (qmul x y) (qmul (naturalPoint d) (qmul (point z) z)) ≐
        qmul (naturalPoint d) (qsub qzero (qmul z (point z))) := by
  have hd := point_naturalPoint (Γ := Γ) d
  ipra_gauss_eq with [hd, hy]

private theorem gram_inv_pull_cross {G' A' F X d b N M : PTm n}
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let Y := rightMap F (rightMap G' X N N M) b N M
    Γ ⊢[PRAAx] same (rightMap (adjoint F b N) Y N b M) (matScale (naturalPoint d) X N M) N M := by
  intro Y
  have p1 := flip (assoc (Γ := Γ) (adjoint F b N) F (rightMap G' X N N M) N b N M)
  have p2 := post (Γ := Γ) (rightMap G' X N N M) M (flip hA'gram)
  have p3 := flip (assoc (Γ := Γ) A' G' X N N N M)
  have p4 := post (Γ := Γ) X M hA'G'
  have p5 := rightMap_scale_left (Γ := Γ) (naturalPoint d) (matId N) X N N M
  have p6 := matScale_congr (.eqRefl (naturalPoint d)) (rightMap_id_left X N M hXcan)
  exact chain p1 (chain p2 (chain p3 (chain p4 (chain p5 p6))))

private theorem gram_inv_pull_diag {G' A' F X d b N M : PTm n}
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let Y := rightMap F (rightMap G' X N N M) b N M
    let Q := rightMap (adjoint X N M) (rightMap G' X N N M) M N M
    Γ ⊢[PRAAx] same (rightMap (adjoint Y b M) Y M b M) (matScale (naturalPoint d) Q M M) M M := by
  intro Y Q
  let GX := rightMap G' X N N M
  have hYadj : Γ ⊢[PRAAx] same (adjoint Y b M) (rightMap (adjoint GX N M) (adjoint F b N) M N b) M b :=
    reverse_product F GX b N M
  have hGXadj : Γ ⊢[PRAAx] same (adjoint GX N M) (rightMap (adjoint X N M) G' M N N) M N :=
    chain (reverse_product G' X N N M) (pre (adjoint X N M) M hG'sa)
  have p1 := post (Γ := Γ) Y M (chain hYadj (post (adjoint F b N) b hGXadj))
  have p2 := assoc (Γ := Γ) (rightMap (adjoint X N M) G' M N N) (adjoint F b N) Y M N b M
  have p3 := pre (Γ := Γ) (rightMap (adjoint X N M) G' M N N) M
    (gram_inv_pull_cross hXcan hA'gram hA'G')
  have p4 := rightMap_scale_right (Γ := Γ) (naturalPoint d) (rightMap (adjoint X N M) G' M N N) X M N M
  have hMid : Γ ⊢[PRAAx] same (rightMap (rightMap (adjoint X N M) G' M N N) X M N M) Q M M :=
    assoc (adjoint X N M) G' X M N N M
  have p5 := matScale_congr (.eqRefl (naturalPoint d)) hMid
  exact chain p1 (chain p2 (chain p3 (chain p4 p5)))

theorem coded_form_diag_positive {G' A' F X d b N M j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    let Q := rightMap (adjoint X N M) (rightMap G' X N N M) M N M
    Γ ⊢[PRAAx] positive (cell Q j j) := by
  intro Q
  let Y := rightMap F (rightMap G' X N N M) b N M
  have hYPos := gram_diag_positive Y b M j hj
  have hScale := read (gram_inv_pull_diag hXcan hG'sa hA'gram hA'G') hj hj
  have hMul : Γ ⊢[PRAAx] cell (rightMap (adjoint Y b M) Y M b M) j j ≐ qmul (naturalPoint d) (cell Q j j) :=
    hScale.eqTrans (matScale_at (naturalPoint d) Q M M j j hj hj)
  have hQcan : Γ ⊢[PRAAx] canonical (cell Q j j) :=
    canonical_at (rightMap_canonical (adjoint X N M) (rightMap G' X N N M) M N M) hj hj
  exact positive_cancel_natural hd hQcan (positive_congr hMul hYPos)

theorem coded_shell_entry_bound {G' A' F X d b N M i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    let Q := rightMap (adjoint X N M) (rightMap G' X N N M) M N M
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell Q j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  intro Q
  let Y := rightMap F (rightMap G' X N N M) b N M
  have hCS := column_cauchy_schwarz F Y b N M i j hi hj
  have hAii : Γ ⊢[PRAAx] cell (rightMap (adjoint F b N) F N b N) i i ≐ cell A' i i :=
    (read hA'gram hi hi).eqSymm
  have hYjj : Γ ⊢[PRAAx]
      cell (rightMap (adjoint Y b M) Y M b M) j j ≐ qmul (naturalPoint d) (cell Q j j) :=
    (read (gram_inv_pull_diag hXcan hG'sa hA'gram hA'G') hj hj).eqTrans
      (matScale_at (naturalPoint d) Q M M j j hj hj)
  have hXY : Γ ⊢[PRAAx]
      cell (rightMap (adjoint F b N) Y N b M) i j ≐ qmul (naturalPoint d) (cell X i j) :=
    (read (gram_inv_pull_cross hXcan hA'gram hA'G') hi hj).eqTrans
      (matScale_at (naturalPoint d) X N M i j hi hj)
  have hSub := positive_congr
    ((qsub_congr (qmul_congr hAii hYjj) (qmul_congr (point_congr hXY) hXY)).eqTrans
      (cs_scale_factor d (cell A' i i) (cell Q j j) (cell X i j))) hCS
  exact positive_cancel_natural hd (qsub_canonical _ _) hSub

theorem coded_gram_inv_definite {G' A' F X d b N M i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx] cell (rightMap (adjoint X N M) (rightMap G' X N N M) M N M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hBound := coded_shell_entry_bound hd hXcan hG'sa hA'gram hA'G' hi hj
  have hPos := positive_cancel_natural hd (qsub_canonical _ _)
    (positive_congr (cs_zero_factor d (cell A' i i) _ (cell X i j) hZero) hBound)
  exact (recode_eq (cell X i j) (canonical_at hXcan hi hj)).eqSymm.eqTrans
    (recode_zero_of_positive_neg_norm (cell X i j) hPos)

theorem coded_isometry_entry_bound_of_gram_inv {G' A' F X G d b N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' X N) G N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell G j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) :=
  positive_congr (qsub_congr (qmul_congr (.eqRefl _) (read hIso hj hj)) (.eqRefl _))
    (coded_shell_entry_bound hd hXcan hG'sa hA'gram hA'G' hi hj)

theorem coded_integer_isometry_box {G' A' F X G d b N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' X N) G N N)
    (hIntA' : Γ ⊢[PRAAx] integerCells A' N)
    (hIntG : Γ ⊢[PRAAx] integerCells G N)
    (hIntX : Γ ⊢[PRAAx] integerCells X N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      (cell A' i i ≐ naturalPoint (natVal (cell A' i i))) ⋏
      (cell G j j ≐ naturalPoint (natVal (cell G j j))) ⋏
      le (d * (zabs (numeratorOf (fstT (cell X i j))) * zabs (numeratorOf (fstT (cell X i j)))))
        (natVal (cell A' i i) * natVal (cell G j j)) := by
  have hApos := positive_congr (read hA'gram hi hi).eqSymm (gram_diag_positive F b N i hi)
  have hAeq := intCell_eq_naturalPoint_of_positive (integerCells_at hIntA' hi hi) hApos
  have hGpos := positive_congr (read hIso hj hj) (coded_form_diag_positive hd hXcan hG'sa hA'gram hA'G' hj)
  have hGeq := intCell_eq_naturalPoint_of_positive (integerCells_at hIntG hj hj) hGpos
  have hBound := coded_isometry_entry_bound_of_gram_inv hd hXcan hG'sa hA'gram hA'G' hIso hi hj
  have hProd : Γ ⊢[PRAAx] qmul (cell A' i i) (cell G j j) ≐
      naturalPoint (natVal (cell A' i i) * natVal (cell G j j)) :=
    (qmul_congr hAeq hGeq).eqTrans (natural_point_mul _ _)
  have hBox := int_box_of_positive_sub (integerCells_at hIntX hi hj)
    (positive_congr (qsub_congr hProd (.eqRefl _)) hBound)
  exact .andI hAeq (.andI hGeq hBox)

end GeneralCodedShellBounds

/-! ## Section 3: General & Tower Cyclotomic Gram Inverses and Automorphism Boxes -/

section TowerShellBounds

theorem kron_canonical (A B m1 n1 m2 n2 : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (kron A B m1 n1 m2 n2) (m1 * m2) (n1 * n2) := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi, hj] using [subst_kron, PTm.subst_mul, subst_cell]
  exact canonical_congr (isKron_at (kron_isKron _ _ _ _ _ _) hi hj) (qmul_canonical _ _)

theorem integerCells_congr_dim {A m1 m2 : PTm n}
    (hm : Γ ⊢[PRAAx] m1 ≐ m2) (h : Γ ⊢[PRAAx] integerCells A m1) :
    Γ ⊢[PRAAx] integerCells A m2 := by
  unfold integerCells SpreadCodedKroneckerDeterminant.integerRow
  ipra_enter [hi, hj] with [hm, h] using [subst_integerCells]
  exact integerCells_at h (lt_congr (.eqRefl _) hm.eqSymm hi) (lt_congr (.eqRefl _) hm.eqSymm hj)

theorem general_lattice_inv_gram (P E : PTm 2) (L x : PTm n)
    (hBases : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))).all) :
    let w := iterWidth P E L x
    let q := iterModulus P E L x
    let N := two * w
    let A := generalLatticeInv P E L x
    let F := kron adjPrimal (iterInvFrame P E L x) (succ two) two q w
    let b := succ two * q
    Γ ⊢[PRAAx] same A (gram F b N) N N := by
  intro w q N A F b
  have hSpec := iter_spec P E L x hBases
  have hInvGram := hSpec.andE₂.andE₂.andE₂.andE₂.andE₁
  have hKronInv := kron_isKron (Γ := Γ) adjBlock (SpreadCodedCyclotomicGramInverse.iterInv P E L x) two two w w
  have hKronF := kron_isKron (Γ := Γ) adjPrimal (iterInvFrame P E L x) (succ two) two q w
  have hKronGram := gram_kron hKronF
  have hSc := scalarCellsEqual_of_isKron hKronInv hKronGram adjBlock_gram hInvGram
  exact same_of_scalarCellsEqual hSc (kron_canonical _ _ two two w w) (rightMap_canonical _ _ _ _ _)

theorem general_lattice_shell_bound (P E : PTm 2) (L x X : PTm n) (M i j : PTm n)
    (hBases : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))).all)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * iterWidth P E L x) M)
    (hi : Γ ⊢[PRAAx] lt i (two * iterWidth P E L x))
    (hj : Γ ⊢[PRAAx] lt j M) :
    let K := generalLattice P E L x
    let A := generalLatticeInv P E L x
    let N := two * iterWidth P E L x
    let d := num 9239 * iterModulus P E L x
    let Q := rightMap (adjoint X N M) (rightMap K X N N M) M N M
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A i i) (cell Q j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hPair := general_lattice_inverse_pair (Γ := Γ) P E L x hBases
  have hGram := general_lattice_inv_gram P E L x hBases
  exact coded_shell_entry_bound hPair.andE₁ hXcan hPair.andE₂.andE₂.andE₂.andE₁ hGram
    hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hi hj

theorem general_lattice_definite (P E : PTm 2) (L x X : PTm n) (M i j : PTm n)
    (hBases : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))).all)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * iterWidth P E L x) M)
    (hi : Γ ⊢[PRAAx] lt i (two * iterWidth P E L x))
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X (two * iterWidth P E L x) M)
        (rightMap (generalLattice P E L x) X (two * iterWidth P E L x) (two * iterWidth P E L x) M)
        M (two * iterWidth P E L x) M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hPair := general_lattice_inverse_pair (Γ := Γ) P E L x hBases
  have hGram := general_lattice_inv_gram P E L x hBases
  exact coded_gram_inv_definite hPair.andE₁ hXcan hPair.andE₂.andE₂.andE₂.andE₁ hGram
    hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hi hj hZero

theorem general_lattice_isometry_bound (P E : PTm 2) (L x X G : PTm n) (i j : PTm n)
    (hBases : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))).all)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * iterWidth P E L x) (two * iterWidth P E L x))
    (hIso : Γ ⊢[PRAAx] same (pull (generalLattice P E L x) X (two * iterWidth P E L x)) G
      (two * iterWidth P E L x) (two * iterWidth P E L x))
    (hi : Γ ⊢[PRAAx] lt i (two * iterWidth P E L x))
    (hj : Γ ⊢[PRAAx] lt j (two * iterWidth P E L x)) :
    let A := generalLatticeInv P E L x
    let d := num 9239 * iterModulus P E L x
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A i i) (cell G j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hPair := general_lattice_inverse_pair (Γ := Γ) P E L x hBases
  have hGram := general_lattice_inv_gram P E L x hBases
  exact coded_isometry_entry_bound_of_gram_inv hPair.andE₁ hXcan hPair.andE₂.andE₂.andE₂.andE₁ hGram
    hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hIso hi hj

private theorem tower_dim_and_mod_eq (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let x0 := pairT s e
    (Γ ⊢[PRAAx] two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0 ≐ two * phi q) ∧
    (Γ ⊢[PRAAx] num 9239 * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0 ≐ num 9239 * q) := by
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
  exact ⟨congrMul (.eqRefl two) ((degree_totient towerAlpha towerBeta x0).eqTrans hPhi),
    congrMul (.eqRefl (num 9239)) ((power_product towerAlpha towerBeta x0).eqTrans hCond)⟩

theorem tower_lattice_inv_gram (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let x0 := pairT s e
    let N := two * phi q
    let A := towerLatticeInv s e
    let F := kron adjPrimal (iterInvFrame bases (exponents towerAlpha towerBeta) (num 5) x0)
      (succ two) two (iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0)
      (iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0)
    let b := succ two * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0
    Γ ⊢[PRAAx] same A (gram F b N) N N := by
  intro q x0 N A F b
  have hN := (tower_dim_and_mod_eq (Γ := Γ) s e).1
  have hGram0 := general_lattice_inv_gram (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) x0
    (bases_guard (Γ := Γ) (num 5) x0)
  have hGram1 := same_congr_dim hN hN hGram0
  have hGramEq : Γ ⊢[PRAAx]
      gram F b (two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0) ≐ gram F b N := by
    ipra_congr (gram (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl F, .eqRefl b, hN]
      using [subst_gram]
  have hGramSame : Γ ⊢[PRAAx]
      same (gram F b (two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0)) (gram F b N) N N := by
    unfold same SpreadMatrixTrace.row
    ipra_enter [hi, hj] with [hGramEq]
    exact cell_congr hGramEq (.eqRefl _) (.eqRefl _)
  exact chain hGram1 hGramSame

theorem tower_lattice_inverse_pair_exact (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let x0 := pairT s e
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let N := two * phi q
    let d := num 9239 * q
    let F := kron adjPrimal (iterInvFrame bases (exponents towerAlpha towerBeta) (num 5) x0)
      (succ two) two (iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0)
      (iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0)
    let b := succ two * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0
    Γ ⊢[PRAAx]
      le one d ⋏
      (integerCells K N ⋏
       (integerCells A N ⋏
        (same (adjoint K N N) K N N ⋏
         (same A (gram F b N) N N ⋏
          same (rightMap A K N N N) (matScale (naturalPoint d) (matId N) N N) N N)))) := by
  intro q x0 K A N d F b
  have hDims := tower_dim_and_mod_eq (Γ := Γ) s e
  have hN := hDims.1
  have hdFull := hDims.2
  have hPair := general_lattice_inverse_pair (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) x0
    (bases_guard (Γ := Γ) (num 5) x0)
  have hNatD : Γ ⊢[PRAAx]
      naturalPoint (num 9239 * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0) ≐
        naturalPoint d := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [hdFull] using [subst_naturalPoint]
  have hdPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) hdFull hPair.andE₁
  have hIntK := integerCells_congr_dim hN hPair.andE₂.andE₁
  have hIntA := integerCells_congr_dim hN hPair.andE₂.andE₂.andE₁
  have hSAK := tower_lattice_self_adjoint (Γ := Γ) s e
  have hAGram := tower_lattice_inv_gram (Γ := Γ) s e
  have hAK := rightMap_scale_id_congr hNatD hN hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI hdPos (.andI hIntK (.andI hIntA (.andI hSAK (.andI hAGram hAK))))

theorem tower_lattice_definite (s e X M i j : PTm n)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        (rightMap (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        M (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_gram_inv_definite hEx.andE₁ hXcan hEx.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hi hj hZero

theorem tower_lattice_isometry_bound (s e X G i j : PTm n)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) G
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let A := towerLatticeInv s e
    let d := num 9239 * q
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A i i) (cell G j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_isometry_entry_bound_of_gram_inv hEx.andE₁ hXcan hEx.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hIso hi hj

theorem tower_lattice_integer_automorphism_box (s e U i j : PTm n)
    (hUcan : Γ ⊢[PRAAx] canonicalCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntU : Γ ⊢[PRAAx] integerCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx] same (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let d := num 9239 * q
    Γ ⊢[PRAAx]
      (cell A i i ≐ naturalPoint (natVal (cell A i i))) ⋏
      (cell K j j ≐ naturalPoint (natVal (cell K j j))) ⋏
      le (d * (zabs (numeratorOf (fstT (cell U i j))) * zabs (numeratorOf (fstT (cell U i j)))))
        (natVal (cell A i i) * natVal (cell K j j)) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_integer_isometry_box hEx.andE₁ hUcan hEx.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hAuto
    hEx.andE₂.andE₂.andE₁ hEx.andE₂.andE₁ hIntU hi hj

end TowerShellBounds

/-! ## Section 4: Split-Neighbor Gram Inverse, Definiteness, and Isometry Entry Bounds -/

section SplitNeighborShellBounds

theorem diagSplit_congr_entries {a a' b b' d d' k N : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b')
    (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] same (diagSplit a b d k N) (diagSplit a' b' d' k N) N N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi, hj] with [ha, hb, hd] using [subst_diagSplit, subst_cell]
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · have hL := (diagSplit_at (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift b))
        (Syn.shift (Syn.shift d)) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift N))
        (var 1) (var 0) hi.wk hj.wk).eqTrans
      (splitDiagEntry_eq _ _ _ _ (var 1) (var 0) Prf.hyp0)
    have hR := (diagSplit_at (Syn.shift (Syn.shift a')) (Syn.shift (Syn.shift b'))
        (Syn.shift (Syn.shift d')) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift N))
        (var 1) (var 0) hi.wk hj.wk).eqTrans
      (splitDiagEntry_eq _ _ _ _ (var 1) (var 0) Prf.hyp0)
    exact hL.eqTrans ((splitDiagVal_congr_args ha.wk hb.wk hd.wk _ _).eqTrans hR.eqSymm)
  · have hL := (diagSplit_at (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift b))
        (Syn.shift (Syn.shift d)) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift N))
        (var 1) (var 0) hi.wk hj.wk).eqTrans
      (splitDiagEntry_ne _ _ _ _ (var 1) (var 0) Prf.hyp0)
    have hR := (diagSplit_at (Syn.shift (Syn.shift a')) (Syn.shift (Syn.shift b'))
        (Syn.shift (Syn.shift d')) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift N))
        (var 1) (var 0) hi.wk hj.wk).eqTrans
      (splitDiagEntry_ne _ _ _ _ (var 1) (var 0) Prf.hyp0)
    exact hL.eqTrans hR.eqSymm

theorem diagSplit_self_adjoint {a b d : PTm n}
    (ha : Γ ⊢[PRAAx] point a ≐ a)
    (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hd : Γ ⊢[PRAAx] point d ≐ d)
    (k N : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (diagSplit a b d k N) N N) (diagSplit a b d k N) N N :=
  chain (adjoint_diagSplit a b d k N) (diagSplit_congr_entries ha hb hd)

theorem diagSplit_mul_inv {a b : PTm n}
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (k N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (diagSplit a b qone k N) (diagSplit b a qone k N) N N N) (matId N) N N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi, hj] with [hab] using [subst_rightMap, subst_diagSplit, subst_matId, subst_qone, subst_cell]
  have hCell := rightMap_diagSplit_left_at (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift b))
    qone (Syn.shift (Syn.shift k)) (diagSplit (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift a))
      qone (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift N))) (Syn.shift (Syn.shift N))
    (var 1) (var 0) hi hj
  have hId := matId_at (Syn.shift (Syn.shift N)) (var 1) (var 0) hi hj
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · have hR := (diagSplit_at (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift a)) qone
        (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift N)) (var 1) (var 0) hi.wk hj.wk).eqTrans
      (splitDiagEntry_eq _ _ _ _ (var 1) (var 0) Prf.hyp0)
    refine hCell.wk.eqTrans ((qmul_congr (.eqRefl _) hR).eqTrans ?_)
    refine Prf.eqTrans ?_ (hId.wk.eqTrans (delta_equal (var 1) (var 0) Prf.hyp0)).eqSymm
    refine .orE (lt_or_le (var 1) (Syn.shift (Syn.shift k))) ?_ ?_
    · exact (qmul_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0) (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)).eqTrans
        hab.wk.wk
    · refine .orE (lt_or_le (var 1) (Syn.shift (Syn.shift k) + Syn.shift (Syn.shift k))) ?_ ?_
      · exact (qmul_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)
          (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)).eqTrans
          ((qmul_commutative _ _).eqTrans hab.wk.wk.wk)
      · exact (qmul_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)
          (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)).eqTrans
          (qmul_one_right qone qone_canonical)
  · have hNe := (diagSplit_at (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift a)) qone
        (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift N)) (var 1) (var 0) hi.wk hj.wk).eqTrans
      (splitDiagEntry_ne _ _ _ _ (var 1) (var 0) Prf.hyp0)
    exact hCell.wk.eqTrans ((qmul_congr (.eqRefl _) hNe).eqTrans
      ((qmul_zero_right _).eqTrans (hId.wk.eqTrans (delta_unequal _ _ Prf.hyp0)).eqSymm))

theorem split_neighbor_gram_inv {G A F d a b k bRows N : PTm n}
    (ha : Γ ⊢[PRAAx] point a ≐ a)
    (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let S := diagSplit a b qone k N
    let Sinv := diagSplit b a qone k N
    let G' := pull G S N
    let A' := pull A Sinv N
    let F' := rightMap F Sinv bRows N N
    Γ ⊢[PRAAx]
      same (adjoint G' N N) G' N N ⋏
      same A' (gram F' bRows N) N N ⋏
      same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N := by
  intro S Sinv G' A' F'
  have hScan : Γ ⊢[PRAAx] canonicalCells S N N :=
    diagSplit_canonical (canonical_congr ha.eqSymm (point_canonical a))
      (canonical_congr hb.eqSymm (point_canonical b)) qone_canonical k N
  have hSsa := diagSplit_self_adjoint ha hb point_one k N
  have hSinvSa := diagSplit_self_adjoint hb ha point_one k N
  have hSinvS := diagSplit_mul_inv ((qmul_commutative b a).eqTrans hab) k N
  have hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N := self_adjoint_pull S hGsa
  have hA'gram : Γ ⊢[PRAAx] same A' (gram F' bRows N) N N := by
    have p1 := post (Γ := Γ) F' N (reverse_product F Sinv bRows N N)
    have p2 := assoc (Γ := Γ) (adjoint Sinv N N) (adjoint F bRows N) F' N N bRows N
    have p3 := pre (Γ := Γ) (adjoint Sinv N N) N
      (flip (assoc (adjoint F bRows N) F Sinv N bRows N N))
    have p4 := pre (Γ := Γ) (adjoint Sinv N N) N (post Sinv N (flip hAgram))
    exact flip (chain p1 (chain p2 (chain p3 p4)))
  have hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N := by
    have pA : Γ ⊢[PRAAx] same A' (rightMap Sinv (rightMap A Sinv N N N) N N N) N N :=
      post (rightMap A Sinv N N N) N hSinvSa
    have pG : Γ ⊢[PRAAx] same G' (rightMap S (rightMap G S N N N) N N N) N N :=
      post (rightMap G S N N N) N hSsa
    have p0 := chain (post G' N pA) (pre (rightMap Sinv (rightMap A Sinv N N N) N N N) N pG)
    have p1 := assoc (Γ := Γ) Sinv (rightMap A Sinv N N N) (rightMap S (rightMap G S N N N) N N N) N N N N
    have p2 := pre (Γ := Γ) Sinv N
      (assoc A Sinv (rightMap S (rightMap G S N N N) N N N) N N N N)
    have p3 := pre (Γ := Γ) Sinv N
      (pre A N (flip (assoc Sinv S (rightMap G S N N N) N N N N)))
    have p4 := pre (Γ := Γ) Sinv N
      (pre A N (post (rightMap G S N N N) N hSinvS))
    have p5 := pre (Γ := Γ) Sinv N
      (pre A N (rightMap_id_left (rightMap G S N N N) N N (rightMap_canonical G S N N N)))
    have p6 := pre (Γ := Γ) Sinv N (flip (assoc A G S N N N N))
    have p7 := pre (Γ := Γ) Sinv N (post S N hAG)
    have p8 := pre (Γ := Γ) Sinv N (rightMap_scale_left (naturalPoint d) (matId N) S N N N)
    have p9 := pre (Γ := Γ) Sinv N
      (matScale_congr (.eqRefl (naturalPoint d)) (rightMap_id_left S N N hScan))
    have p10 := rightMap_scale_right (Γ := Γ) (naturalPoint d) Sinv S N N N
    have p11 := matScale_congr (.eqRefl (naturalPoint d)) hSinvS
    exact chain p0 (chain p1 (chain p2 (chain p3 (chain p4 (chain p5
      (chain p6 (chain p7 (chain p8 (chain p9 (chain p10 p11))))))))))
  exact .andI hG'sa (.andI hA'gram hA'G')

theorem split_neighbor_definite {G A F X d a b k bRows N M i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] point a ≐ a)
    (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X N M) (rightMap (pull G (diagSplit a b qone k N) N) X N N M) M N M) j j ≐
        qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hInv := split_neighbor_gram_inv (d := d) (k := k) ha hb hab hGsa hAgram hAG
  exact coded_gram_inv_definite hd hXcan hInv.andE₁ hInv.andE₂.andE₁ hInv.andE₂.andE₂ hi hj hZero

theorem split_neighbor_isometry_bound {G A F X G0 d a b k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] point a ≐ a)
    (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIso : Γ ⊢[PRAAx] same (pull (pull G (diagSplit a b qone k N) N) X N) G0 N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let Sinv := diagSplit b a qone k N
    let A' := pull A Sinv N
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell G0 j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hInv := split_neighbor_gram_inv (d := d) (k := k) ha hb hab hGsa hAgram hAG
  exact coded_isometry_entry_bound_of_gram_inv hd hXcan hInv.andE₁ hInv.andE₂.andE₁ hInv.andE₂.andE₂
    hIso hi hj

theorem tower_split_neighbor_definite (s e p k X M i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        (rightMap
          (pull (towerLattice s e)
            (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        M (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact split_neighbor_definite hEx.andE₁ (point_naturalPoint p) (point_ofGaussian_oneCode hp)
    (qmul_naturalPoint_ofGaussian_oneCode hp)
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hXcan hi hj hZero

theorem tower_split_neighbor_isometry_bound (s e p k X G0 i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx]
      same
        (pull
          (pull (towerLattice s e)
            (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        G0 (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    let d := num 9239 * q
    let Sinv := diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N
    let A' := pull (towerLatticeInv s e) Sinv N
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell G0 j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact split_neighbor_isometry_bound hEx.andE₁ (point_naturalPoint p) (point_ofGaussian_oneCode hp)
    (qmul_naturalPoint_ofGaussian_oneCode hp)
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hXcan hIso hi hj

end SplitNeighborShellBounds

#print axioms column_cauchy_schwarz
#print axioms coded_shell_entry_bound
#print axioms coded_gram_inv_definite
#print axioms coded_integer_isometry_box
#print axioms general_lattice_inv_gram
#print axioms tower_lattice_definite
#print axioms tower_lattice_integer_automorphism_box
#print axioms split_neighbor_gram_inv
#print axioms tower_split_neighbor_isometry_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds
