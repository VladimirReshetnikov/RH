import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-!
# Coded Lattice Geometry, Two-Form Commutation, and Split Diagonal Neighbors

Develops variable-rank `N` coded lattice geometry tools on top of `SpreadCodedMatrixAlgebra`,
`SpreadPairingPositive`, and `SpreadCodedPAdicIntegrality`:
1. Diagonal Gram dominance (`coded_gram_entry_bound`), isometry entry bound, and vanishing of
   isometric entries above a zero Gram diagonal (`coded_isometry_zero_of_zero_diag`).
2. Commutation of trace-form operators preserving two bilinear forms `(G, H)` (`coded_commute_of_two_forms`)
   and algebraic closure under products, sums, differences, and scalar multiples (`coded_trace_family_commute`).
3. Diagonal split neighbor matrices `diagSplit a b d k N` and entrywise `p`-integrality under
   block `p`-divisibility for split Kneser `p`-neighbors (`coded_split_neighbor`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedLatticeGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive positive_integer_cancel)
open RationalRepresentations (represents_self)
open RationalGaussianEmbedding (embed embed_canonical embed_negative scalar_recode_represents)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_sum
  positiveTerms positive_term natural_representation numerator)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalHorner (qzero qadd qmul canonical canonical_congr canonical_unique represents
  represents_congr ofGaussian ofGaussian_canonical ofGaussian_represents qmul_canonical
  qmul_represents qadd_canonical subst_qzero subst_qadd subst_qmul)
open GaussianRationalSyntheticDivision (qone qzero_canonical qzero_add
  qadd_congr qmul_congr qsub_congr qmul_zero_left qmul_zero_right subst_qone)
open GaussianRationalMetric (qnegative qnegative_canonical qsub qnormSq qnormSq_represents)
open GaussianRationalConjugation (point point_congr point_zero point_one point_canonical
  point_represents subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical recode_represents subst_recode)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalFiniteRoots (canonical_zero_of_represented_norm_zero)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open ComplexLogarithmRemainder (re im code scale oneCode normSq eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_scale im_scale re_one im_one)
open GaussianDominantPairAlgebra (scalar_representation_cross)
open LeanProofs.IPRA.Analysis.QSumTactics (qsum_split_of_le)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open GaussianScalarColumnSelection (cell_congr)
open SpreadOrthogonalProjector (adjoint gram adjoint_at subst_adjoint)
open SpreadMatrixTrace (same row chain pre post flip read assoc star reverse_product subst_same)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedMatrixAlgebra (matAdd matSub matScale matId matAdd_congr matSub_congr matScale_congr
  matId_at matAdd_at matSub_at matScale_at rightMap_canonical adjoint_canonical canonicalCells
  canonicalRow canonical_at canonical_of_same same_refl rightMap_id_left rightMap_id_left_at
  rightMap_id_right_at rightMap_scale_left rightMap_scale_right rightMap_add_left rightMap_add_right
  rightMap_sub_left rightMap_sub_right adjoint_id matScale_one subst_matId subst_matScale
  subst_matAdd subst_matSub subst_canonicalCells subst_canonicalRow)
open SpreadCodedPAdicIntegrality (sDivisible qDivisible qIntegral matDivisible matIntegral
  qDivisible_congr qDivisible_congr_exp qDivisible_mono qDivisible_of_represents
  qIntegral_qone qDivisible_qmul qDivisible_recode matDivisible_at matDivisible_of_same
  subst_qIntegral subst_qDivisible subst_matDivisible subst_matIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_of_eq {T T' M N : PTm n} (h : Γ ⊢[PRAAx] T ≐ T') :
    Γ ⊢[PRAAx] same T T' M N := by
  unfold same row
  ipra_enter [hi, hj] with [h]
  exact cell_congr h (.eqRefl _) (.eqRefl _)

private theorem norm_positive (q : PTm n) : Γ ⊢[PRAAx] positive (qmul q (point q)) := by
  have hd := raw_den_positive (Γ := Γ) q
  exact positive_congr (actual_squared_norm q).eqSymm
    (GaussianPositiveRealArithmetic.positive_embed _
      (GaussianRationalL1.nonnegative_of_representation _ _ _ (Common.one_le_mul _ _ hd hd)
        (qnormSq_represents _ _ _ hd (raw_represents _))))

/-! ## Gram Positivity and Coded Isometry Entry Bounds -/

theorem gram_pull_eq (B M N : PTm n) :
    Γ ⊢[PRAAx] same (gram B M N) (rightMap (adjoint B M N) B N M N) N N :=
  same_refl _ N N

private theorem qsub_split_cancel (a u b : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qadd a u) b) u ≐ qadd a b := by
  ipra_gauss_eq

theorem sum_positive_sub_term (f : PTm 2) (M x i : PTm n)
    (ht : Γ ⊢[PRAAx] positiveTerms f M x) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] positive (qsub (GaussianRationalFiniteSum.sum f M x) (inst2 f i x)) := by
  have hSplit := qsum_split_of_le f (N := M) (A := succ i) (x := x) hi
  have hSucc := GaussianRationalFiniteSum.sum_succ (Γ := Γ) f i x
  have hEq : Γ ⊢[PRAAx]
      qsub (GaussianRationalFiniteSum.sum f M x) (inst2 f i x) ≐
        qadd (GaussianRationalFiniteSum.sum f i x)
          (GaussianRationalFiniteSum.sum (offB f) (monus M (succ i)) (pairT (succ i) x)) :=
    (qsub_congr (hSplit.eqTrans (qadd_congr hSucc (.eqRefl _))) (.eqRefl _)).eqTrans
      (qsub_split_cancel _ _ _)
  have ha : Γ ⊢[PRAAx] positive (GaussianRationalFiniteSum.sum f i x) := by
    refine positive_sum f i x ?_
    unfold positiveTerms
    ipra_enter [hj] with [ht, hi] using [GaussianPositiveRealArithmetic.subst_positiveTerms]
    exact positive_term f _ _ (var 0) ht (lt_of_lt_of_le Prf.hyp0 (le_of_lt hi))
  have hb : Γ ⊢[PRAAx]
      positive (GaussianRationalFiniteSum.sum (offB f) (monus M (succ i)) (pairT (succ i) x)) := by
    refine positive_sum (offB f) (monus M (succ i)) (pairT (succ i) x) ?_
    unfold positiveTerms
    ipra_enter [hj] with [ht, hi]
      using [GaussianPositiveRealArithmetic.subst_positiveTerms, PTm.subst_monus,
        ConciseIPRA.PTm.subst_succ, subst_pairT]
    have hSum : _ ⊢[PRAAx]
        lt (succ (Syn.shift i) + var 0) (Syn.shift M) :=
      le_congr
        (add_succ (succ (Syn.shift i)) (var 0))
        (eq_add_of_le hi).eqSymm
        (Common.add_le_add (le_refl (succ (Syn.shift i))) Prf.hyp0)
    have hpt := positive_term f (Syn.shift M) (Syn.shift x) (succ (Syn.shift i) + var 0) ht hSum
    exact positive_congr
      (inst2_offB_pair f (var 0) (succ (Syn.shift i)) (Syn.shift x)).eqSymm hpt
  exact positive_congr hEq.eqSymm (positive_add _ _ ha hb)

theorem coded_gram_entry_bound (A M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      positive (qsub (cell (rightMap (adjoint A M N) A N M N) j j)
        (qmul (cell A i j) (point (cell A i j)))) := by
  have hCell := right_map_cell (adjoint A M N) A N M N j j hj hj
  have hTerm : Γ ⊢[PRAAx]
      inst2 scalarBody i (scalarData (adjoint A M N) A j j) ≐
        qmul (cell A i j) (point (cell A i j)) :=
    (scalar_body_at (adjoint A M N) A j j i).eqTrans
      ((qmul_congr (adjoint_at A M N i j hi hj) (.eqRefl _)).eqTrans (qmul_commutative _ _))
  have hPosTerms : Γ ⊢[PRAAx]
      positiveTerms scalarBody M (scalarData (adjoint A M N) A j j) := by
    unfold positiveTerms
    ipra_enter [hr] with [hj] using [subst_scalarData, subst_adjoint]
    have ha := adjoint_at (Syn.shift A) (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift j) Prf.hyp0 hj
    exact positive_congr ((scalar_body_at _ _ _ _ _).eqTrans
      ((qmul_congr ha (.eqRefl _)).eqTrans (qmul_commutative _ _))).eqSymm (norm_positive _)
  exact positive_congr (qsub_congr hCell.eqSymm hTerm)
    (sum_positive_sub_term scalarBody M (scalarData (adjoint A M N) A j j) i hPosTerms hi)

theorem coded_isometry_entry_bound {A M N i j : PTm n}
    (h : Γ ⊢[PRAAx] same (rightMap (adjoint A M N) A N M N) (matId N) N N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] positive (qsub qone (qmul (cell A i j) (point (cell A i j)))) := by
  have h1 : Γ ⊢[PRAAx] cell (rightMap (adjoint A M N) A N M N) j j ≐ qone :=
    (read h hj hj).eqTrans ((matId_at N j j hj hj).eqTrans (delta_equal j j (.eqRefl j)))
  exact positive_congr (qsub_congr h1 (.eqRefl _)) (coded_gram_entry_bound A M N i j hi hj)

theorem recode_zero_of_positive_neg_norm (q : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub qzero (qmul q (point q)))) :
    Γ ⊢[PRAAx] recode q ≐ qzero := by
  let a := rawGaussian q
  let E := rawDen q
  let s := qnormSq q
  let ns := RationalArithmetic.negative s
  let r := RationalArithmetic.recode ns
  have hE := raw_den_positive (Γ := Γ) q
  have hPosEmbed : Γ ⊢[PRAAx] positive (embed ns) := by
    have he1 : Γ ⊢[PRAAx] qsub qzero (qmul q (point q)) ≐ qnegative (embed s) :=
      (qsub_congr (.eqRefl _) (actual_squared_norm q)).eqTrans
        (qzero_add _ (qnegative_canonical _))
    exact positive_congr (he1.eqTrans (embed_negative s).eqSymm) h
  have hrSign : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign r :=
    GaussianPositiveRealArithmetic.sign_congr (fst_pair r RationalGaussianEmbedding.scalarZero)
      hPosEmbed.andE₂
  have hNatRep := natural_representation r hrSign
  have hRecRep : Γ ⊢[PRAAx] RationalArithmetic.represents r (-numeratorOf s) (denominatorOf s) :=
    scalar_recode_represents ns _ _ (RationalArithmetic.negative_value s)
  have hNormRep := qnormSq_represents q a E hE (raw_represents q)
  have hCross1 := scalar_representation_cross r (ZT.ofNat (numerator r)) (-numeratorOf s)
    (denominatorOf r) (denominatorOf s) hNatRep hRecRep
  have hCross2 := scalar_representation_cross s (numeratorOf s) (ZT.ofNat (normSq a))
    (denominatorOf s) (E * E) (represents_self s) hNormRep
  have hComb : Γ ⊢[PRAAx]
      ZT.eq (ZT.ofNat (numerator r * (E * E) + normSq a * denominatorOf r) *
        ZT.ofNat (denominatorOf s)) (ZT.ofNat zero * ZT.ofNat (denominatorOf s)) := by
    apply ZT.derive
    have e1 := ZT.toZ_eq hCross1
    have e2 := ZT.toZ_eq hCross2
    simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, Q.mk_zero,
      map_add, map_mul, map_zero] at e1 e2 ⊢
    linear_combination e1 * (Groth.ι (IPRA.Q.mk Γ E) * Groth.ι (IPRA.Q.mk Γ E)) -
      e2 * Groth.ι (IPRA.Q.mk Γ (denominatorOf r))
  have hCancel := positive_integer_cancel (denominatorOf s)
    (ZT.ofNat (numerator r * (E * E) + normSq a * denominatorOf r)) (ZT.ofNat zero)
    (denominator_positive s) hComb
  have hSumZero : Γ ⊢[PRAAx] numerator r * (E * E) + normSq a * denominatorOf r ≐ zero :=
    deriveNat (by simpa [ZT.toZ_ofNat] using ZT.toZ_eq hCancel)
  have hProdZero : Γ ⊢[PRAAx] normSq a * denominatorOf r ≐ zero :=
    Common.add_eq_zero_left ((add_comm _ _).eqTrans hSumZero)
  have hNormZero : Γ ⊢[PRAAx] normSq a ≐ zero :=
    .orE (zero_or_zero_of_mul hProdZero) Prf.hyp0
      (.botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl one) Prf.hyp0
        (denominator_positive r).wk) (zero_le one))))
  exact canonical_zero_of_represented_norm_zero (recode q) a E (recode_canonical q) hE
    (recode_represents q) hNormZero

theorem coded_isometry_zero_of_zero_diag {A M N i j : PTm n}
    (h : Γ ⊢[PRAAx] cell (rightMap (adjoint A M N) A N M N) j j ≐ qzero)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ qzero :=
  recode_zero_of_positive_neg_norm (cell A i j)
    (positive_congr (qsub_congr h (.eqRefl _)) (coded_gram_entry_bound A M N i j hi hj))

/-! ## Commutation of Trace-Form Operators Preserving Two Bilinear Forms -/

private theorem left_cancel_Ustar_G {A G U V X N δ : PTm n}
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hVstarUstar : Γ ⊢[PRAAx]
      same (rightMap (adjoint V N N) (adjoint U N N) N N N) (matId N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap (rightMap A (adjoint V N N) N N N)
        (rightMap (adjoint U N N) (rightMap G X N N N) N N N) N N N)
        (matScale δ X N N) N N := by
  let Vstar := adjoint V N N
  let Ustar := adjoint U N N
  have h1 := assoc (Γ := Γ) A Vstar (rightMap Ustar (rightMap G X N N N) N N N) N N N N
  have h2 := pre (Γ := Γ) A N
    (chain (flip (assoc Vstar Ustar (rightMap G X N N N) N N N N))
      (chain (post (rightMap G X N N N) N hVstarUstar)
        (rightMap_id_left (rightMap G X N N N) N N (rightMap_canonical G X N N N))))
  have h3 := flip (assoc (Γ := Γ) A G X N N N N)
  have h4 := chain (post X N hAG)
    (chain (rightMap_scale_left δ (matId N) X N N N)
      (matScale_congr (.eqRefl δ) (rightMap_id_left X N N hXcan)))
  exact chain h1 (chain h2 (chain h3 h4))

theorem coded_commute_of_two_forms {A G H U V δ N : PTm n}
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hG : Γ ⊢[PRAAx] same (pull G U N) G N N)
    (hH : Γ ⊢[PRAAx] same (pull H U N) H N N)
    (hUV : Γ ⊢[PRAAx] same (rightMap U V N N N) (matId N) N N) :
    Γ ⊢[PRAAx]
      same (matScale δ (rightMap U (rightMap A H N N N) N N N) N N)
        (matScale δ (rightMap (rightMap A H N N N) U N N N) N N) N N := by
  let Ustar := adjoint U N N
  let T := rightMap A H N N N
  have hHcan : Γ ⊢[PRAAx] canonicalCells H N N :=
    canonical_of_same (flip hH) (rightMap_canonical Ustar (rightMap H U N N N) N N N)
  have hVstarUstar : Γ ⊢[PRAAx] same (rightMap (adjoint V N N) Ustar N N N) (matId N) N N :=
    chain (flip (reverse_product U V N N N)) (chain (star hUV) (adjoint_id N))
  have hGAH : Γ ⊢[PRAAx] same (rightMap G T N N N) (matScale δ H N N) N N :=
    chain (flip (assoc G A H N N N N))
      (chain (post H N hGA)
        (chain (rightMap_scale_left δ (matId N) H N N N)
          (matScale_congr (.eqRefl δ) (rightMap_id_left H N N hHcan))))
  have hSide1 : Γ ⊢[PRAAx]
      same (rightMap Ustar (rightMap G (rightMap U T N N N) N N N) N N N)
        (matScale δ H N N) N N := by
    have p1 := pre (Γ := Γ) Ustar N (flip (assoc G U T N N N N))
    have p2 := flip (assoc (Γ := Γ) Ustar (rightMap G U N N N) T N N N N)
    exact chain p1 (chain p2 (chain (post T N hG) hGAH))
  have hSide2 : Γ ⊢[PRAAx]
      same (rightMap Ustar (rightMap G (rightMap T U N N N) N N N) N N N)
        (matScale δ H N N) N N := by
    have p1 := pre (Γ := Γ) Ustar N (flip (assoc G T U N N N N))
    have p2 := pre (Γ := Γ) Ustar N (post U N hGAH)
    have p3 := pre (Γ := Γ) Ustar N (rightMap_scale_left δ H U N N N)
    have p4 := rightMap_scale_right (Γ := Γ) δ Ustar (rightMap H U N N N) N N N
    exact chain p1 (chain p2 (chain p3 (chain p4 (matScale_congr (.eqRefl δ) hH))))
  have hMid := pre (Γ := Γ) (rightMap A (adjoint V N N) N N N) N (chain hSide1 (flip hSide2))
  have hC1 := left_cancel_Ustar_G (rightMap_canonical U T N N N) hAG hVstarUstar
  have hC2 := left_cancel_Ustar_G (rightMap_canonical T U N N N) hAG hVstarUstar
  exact chain (flip hC1) (chain hMid hC2)

theorem coded_commute_of_two_forms_unit {A G H U V N : PTm n}
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matId N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matId N) N N)
    (hG : Γ ⊢[PRAAx] same (pull G U N) G N N)
    (hH : Γ ⊢[PRAAx] same (pull H U N) H N N)
    (hUV : Γ ⊢[PRAAx] same (rightMap U V N N N) (matId N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap U (rightMap A H N N N) N N N)
        (rightMap (rightMap A H N N N) U N N N) N N := by
  have h1 := matScale_one (rightMap U (rightMap A H N N N) N N N) N N
    (rightMap_canonical (Γ := Γ) U (rightMap A H N N N) N N N)
  have h2 := matScale_one (rightMap (rightMap A H N N N) U N N N) N N
    (rightMap_canonical (Γ := Γ) (rightMap A H N N N) U N N N)
  have hAG' := chain hAG (flip (matScale_one (matId N) N N (SpreadCodedMatrixAlgebra.matId_canonical N)))
  have hGA' := chain hGA (flip (matScale_one (matId N) N N (SpreadCodedMatrixAlgebra.matId_canonical N)))
  exact chain (flip h1) (chain (coded_commute_of_two_forms hAG' hGA' hG hH hUV) h2)

theorem commute_rightMap {U T₁ T₂ N : PTm n}
    (h1 : Γ ⊢[PRAAx] same (rightMap U T₁ N N N) (rightMap T₁ U N N N) N N)
    (h2 : Γ ⊢[PRAAx] same (rightMap U T₂ N N N) (rightMap T₂ U N N N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap U (rightMap T₁ T₂ N N N) N N N)
        (rightMap (rightMap T₁ T₂ N N N) U N N N) N N := by
  have p1 := flip (assoc (Γ := Γ) U T₁ T₂ N N N N)
  have p2 := post (Γ := Γ) T₂ N h1
  have p3 := assoc (Γ := Γ) T₁ U T₂ N N N N
  have p4 := pre (Γ := Γ) T₁ N h2
  have p5 := flip (assoc (Γ := Γ) T₁ T₂ U N N N N)
  exact chain p1 (chain p2 (chain p3 (chain p4 p5)))

theorem commute_matAdd {U T₁ T₂ N : PTm n}
    (h1 : Γ ⊢[PRAAx] same (rightMap U T₁ N N N) (rightMap T₁ U N N N) N N)
    (h2 : Γ ⊢[PRAAx] same (rightMap U T₂ N N N) (rightMap T₂ U N N N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap U (matAdd T₁ T₂ N N) N N N)
        (rightMap (matAdd T₁ T₂ N N) U N N N) N N :=
  chain (rightMap_add_right U T₁ T₂ N N N)
    (chain (matAdd_congr h1 h2) (flip (rightMap_add_left T₁ T₂ U N N N)))

theorem commute_matSub {U T₁ T₂ N : PTm n}
    (h1 : Γ ⊢[PRAAx] same (rightMap U T₁ N N N) (rightMap T₁ U N N N) N N)
    (h2 : Γ ⊢[PRAAx] same (rightMap U T₂ N N N) (rightMap T₂ U N N N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap U (matSub T₁ T₂ N N) N N N)
        (rightMap (matSub T₁ T₂ N N) U N N N) N N :=
  chain (rightMap_sub_right U T₁ T₂ N N N)
    (chain (matSub_congr h1 h2) (flip (rightMap_sub_left T₁ T₂ U N N N)))

theorem commute_matScale {U T N : PTm n} (c : PTm n)
    (h : Γ ⊢[PRAAx] same (rightMap U T N N N) (rightMap T U N N N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap U (matScale c T N N) N N N)
        (rightMap (matScale c T N N) U N N N) N N :=
  chain (rightMap_scale_right c U T N N N)
    (chain (matScale_congr (.eqRefl c) h) (flip (rightMap_scale_left c T U N N N)))

theorem coded_trace_family_commute {A G H₁ H₂ U V N : PTm n} (c₁ c₂ : PTm n)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matId N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matId N) N N)
    (hG : Γ ⊢[PRAAx] same (pull G U N) G N N)
    (hH₁ : Γ ⊢[PRAAx] same (pull H₁ U N) H₁ N N)
    (hH₂ : Γ ⊢[PRAAx] same (pull H₂ U N) H₂ N N)
    (hUV : Γ ⊢[PRAAx] same (rightMap U V N N N) (matId N) N N) :
    Γ ⊢[PRAAx]
      same (rightMap U (rightMap (rightMap A H₁ N N N) (rightMap A H₂ N N N) N N N) N N N)
        (rightMap (rightMap (rightMap A H₁ N N N) (rightMap A H₂ N N N) N N N) U N N N) N N ⋏
      same (rightMap U (matAdd (matScale c₁ (rightMap A H₁ N N N) N N)
          (matScale c₂ (rightMap A H₂ N N N) N N) N N) N N N)
        (rightMap (matAdd (matScale c₁ (rightMap A H₁ N N N) N N)
          (matScale c₂ (rightMap A H₂ N N N) N N) N N) U N N N) N N := by
  have hc1 := coded_commute_of_two_forms_unit hAG hGA hG hH₁ hUV
  have hc2 := coded_commute_of_two_forms_unit hAG hGA hG hH₂ hUV
  exact .andI (commute_rightMap hc1 hc2)
    (commute_matAdd (commute_matScale c₁ hc1) (commute_matScale c₂ hc2))

/-! ## Diagonal Split Neighbor Matrices and Block `p`-Integrality -/

def splitDiagVal (a b d k i : PTm n) : PTm n :=
  RationalArithmetic.select (sg (monus k i))
    (RationalArithmetic.select (sg (monus (k + k) i)) d b) a

def splitDiagEntry (a b d k i j : PTm n) : PTm n :=
  RationalArithmetic.select (eqb i j) qzero (splitDiagVal a b d k i)

ipra_subst splitDiagVal
ipra_subst splitDiagEntry [subst_splitDiagVal, subst_qzero]

private def diagSplitBody : PTm 3 :=
  splitDiagEntry (fstT (var 2)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (sndT (sndT (sndT (var 2)))) (var 0) (var 1)

def diagSplit (a b d k N : PTm n) : PTm n :=
  table diagSplitBody N N (pairT a (pairT b (pairT d k)))

ipra_subst diagSplit [subst_table, subst_pairT]

theorem diagSplit_at (a b d k N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (diagSplit a b d k N) i j ≐ splitDiagEntry a b d k i j := by
  refine (table_lookup diagSplitBody N N (pairT a (pairT b (pairT d k))) i j hi hj).eqTrans ?_
  simp only [diagSplitBody, subst_splitDiagEntry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (splitDiagEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair a _, (congrFst (snd_pair a _)).eqTrans (fst_pair b _),
      (congrFst ((congrSnd (snd_pair a _)).eqTrans (snd_pair b _))).eqTrans (fst_pair d k),
      (congrSnd ((congrSnd (snd_pair a _)).eqTrans (snd_pair b _))).eqTrans (snd_pair d k),
      .eqRefl i, .eqRefl j] using [subst_splitDiagEntry]

theorem splitDiagVal_lt (a b d k i : PTm n) (h : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ a :=
  RationalArithmetic.select_one _ _ _ (sg_lt h)

theorem splitDiagVal_mid (a b d k i : PTm n) (h1 : Γ ⊢[PRAAx] le k i)
    (h2 : Γ ⊢[PRAAx] lt i (k + k)) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ b :=
  (RationalArithmetic.select_zero _ _ _ (sg_le h1)).eqTrans
    (RationalArithmetic.select_one _ _ _ (sg_lt h2))

theorem splitDiagVal_tail (a b d k i : PTm n) (h : Γ ⊢[PRAAx] le (k + k) i) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ d :=
  (RationalArithmetic.select_zero _ _ _ (sg_le (le_trans (le_add_right k k) h))).eqTrans
    (RationalArithmetic.select_zero _ _ _ (sg_le h))

theorem splitDiagVal_canonical {a b d : PTm n} (ha : Γ ⊢[PRAAx] canonical a)
    (hb : Γ ⊢[PRAAx] canonical b) (hd : Γ ⊢[PRAAx] canonical d) (k i : PTm n) :
    Γ ⊢[PRAAx] canonical (splitDiagVal a b d k i) := by
  refine .orE (lt_or_le i k) (canonical_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0) ha.wk) ?_
  refine .orE (lt_or_le i (k + k))
    (canonical_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp0.wk Prf.hyp0) hb.wk.wk)
    (canonical_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0) hd.wk.wk)

theorem splitDiagVal_congr_args {a a' b b' d d' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') (hd : Γ ⊢[PRAAx] d ≐ d') (k i : PTm n) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ splitDiagVal a' b' d' k i := by
  ipra_congr (splitDiagVal (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [ha, hb, hd, .eqRefl k, .eqRefl i] using [subst_splitDiagVal]

private theorem splitDiagVal_congr_idx (a b d k : PTm n) {i j : PTm n}
    (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] splitDiagVal a b d k i ≐ splitDiagVal a b d k j := by
  ipra_congr (splitDiagVal (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl a, .eqRefl b, .eqRefl d, .eqRefl k, h] using [subst_splitDiagVal]

theorem splitDiagEntry_eq (a b d k i j : PTm n) (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] splitDiagEntry a b d k i j ≐ splitDiagVal a b d k i :=
  RationalArithmetic.select_one _ _ _ (eqb_of_eq h)

theorem splitDiagEntry_ne (a b d k i j : PTm n) (h : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] splitDiagEntry a b d k i j ≐ qzero :=
  RationalArithmetic.select_zero _ _ _ (eqb_of_ne h)

theorem diagSplit_canonical {a b d : PTm n} (ha : Γ ⊢[PRAAx] canonical a)
    (hb : Γ ⊢[PRAAx] canonical b) (hd : Γ ⊢[PRAAx] canonical d) (k N : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (diagSplit a b d k N) N N := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi, hj] with [ha, hb, hd] using [subst_diagSplit]
  refine canonical_congr (diagSplit_at _ _ _ _ _ _ _ hi hj) ?_
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact canonical_congr (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0)
      (splitDiagVal_canonical ha.wk hb.wk hd.wk _ _)
  · exact canonical_congr (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0) qzero_canonical

theorem adjoint_diagSplit (a b d k N : PTm n) :
    Γ ⊢[PRAAx]
      same (adjoint (diagSplit a b d k N) N N)
        (diagSplit (point a) (point b) (point d) k N) N N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_adjoint, subst_diagSplit, subst_point]
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (diagSplit_at _ _ _ _ _ _ _ hj hi)).eqTrans
      (Prf.eqTrans ?_ (diagSplit_at _ _ _ _ _ _ _ hi hj).eqSymm))
  refine .orE (eq_or_ne (var 0) (var 1)) ?_ ?_
  · refine (point_congr (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0)).eqTrans ?_
    refine .eqTrans ?_ (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0.eqSymm).eqSymm
    refine .orE (lt_or_le (var 1) (Syn.shift (Syn.shift k))) ?_ ?_
    · refine ((point_congr (splitDiagVal_lt _ _ _ _ _
        (lt_congr Prf.hyp0.wk.eqSymm (.eqRefl _) Prf.hyp0))).eqTrans ?_).eqTrans
        (splitDiagVal_lt _ _ _ _ _ Prf.hyp0).eqSymm
      exact .eqRefl _
    · refine .orE (lt_or_le (var 1) (Syn.shift (Syn.shift k) + Syn.shift (Syn.shift k))) ?_ ?_
      · exact ((point_congr (splitDiagVal_mid _ _ _ _ _
          (le_congr (.eqRefl _) Prf.hyp0.wk.wk.eqSymm Prf.hyp0.wk)
          (lt_congr Prf.hyp0.wk.wk.eqSymm (.eqRefl _) Prf.hyp0))).eqTrans
          (splitDiagVal_mid _ _ _ _ _ Prf.hyp0.wk Prf.hyp0).eqSymm)
      · exact ((point_congr (splitDiagVal_tail _ _ _ _ _
          (le_congr (.eqRefl _) Prf.hyp0.wk.wk.eqSymm Prf.hyp0))).eqTrans
          (splitDiagVal_tail _ _ _ _ _ Prf.hyp0).eqSymm)
  · exact (point_congr (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0)).eqTrans
      (point_zero.eqTrans
        (splitDiagEntry_ne _ _ _ _ _ _ (.impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm))).eqSymm)

private theorem qmul_one_right_of_qmul (w x : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul w x) qone ≐ qmul w x := by
  ipra_gauss_eq

private theorem qmul_one_left_of_qmul (w x : PTm n) :
    Γ ⊢[PRAAx] qmul qone (qmul w x) ≐ qmul w x := by
  ipra_gauss_eq

theorem rightMap_diagSplit_left_at (a b d k X N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      cell (rightMap (diagSplit a b d k N) X N N N) i j ≐
        qmul (splitDiagVal a b d k i) (cell X i j) := by
  let D := diagSplit a b d k N
  let wi := splitDiagVal a b d k i
  let X' := matScale wi X N N
  have h1 := right_map_cell D X N N N i j hi hj
  have h2 := right_map_cell (matId N) X' N N N i j hi hj
  have hEqSum : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum scalarBody N (scalarData D X i j) ≐
        GaussianRationalFiniteSum.sum scalarBody N (scalarData (matId N) X' i j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody N
      (scalarData D X i j) (scalarData (matId N) X' i j) ?_
    unfold GaussianRationalFiniteSum.termsEqual
    dsimp only [D, X', wi]
    ipra_enter [ht] with [hi, hj] using [subst_scalarData, subst_diagSplit, subst_matId,
      subst_matScale, subst_splitDiagVal]
    let a' := Syn.shift a
    let b' := Syn.shift b
    let d' := Syn.shift d
    let k' := Syn.shift k
    let N' := Syn.shift N
    refine (scalar_body_at _ _ _ _ (var 0)).eqTrans
      (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ (var 0)).eqSymm)
    refine .orE (eq_or_ne (var 0) (Syn.shift i)) ?_ ?_
    · have hcD := (diagSplit_at a' b' d' k' N' (Syn.shift i) (var 0) hi.wk ht.wk).eqTrans
        (splitDiagEntry_eq a' b' d' k' (Syn.shift i) (var 0) Prf.hyp0.eqSymm)
      have hcId := (matId_at N' (Syn.shift i) (var 0) hi.wk ht.wk).eqTrans
        (delta_equal _ _ Prf.hyp0.eqSymm)
      have hcX' := matScale_at (splitDiagVal a' b' d' k' (Syn.shift i))
        (Syn.shift X) N' N' (var 0) (Syn.shift j)
        (ht.wk (ψ := var 0 ≐ Syn.shift i)) (hj.wk (ψ := var 0 ≐ Syn.shift i))
      exact (qmul_congr hcD (.eqRefl _)).eqTrans
        ((qmul_one_left_of_qmul _ _).eqSymm.eqTrans (qmul_congr hcId.eqSymm hcX'.eqSymm))
    · have hne : (neg (var 0 ≐ Syn.shift i) :: lt (var 0) N' :: Γ.map Fm.shift) ⊢[PRAAx]
          neg (Syn.shift i ≐ var 0) := Order.ne_symm Prf.hyp0
      have hcD := (diagSplit_at a' b' d' k' N' (Syn.shift i) (var 0) hi.wk ht.wk).eqTrans
        (splitDiagEntry_ne a' b' d' k' (Syn.shift i) (var 0) hne)
      have hcId := (matId_at N' (Syn.shift i) (var 0) hi.wk ht.wk).eqTrans
        (delta_unequal _ _ hne)
      exact (qmul_congr hcD (.eqRefl _)).eqTrans
        ((qmul_zero_left _).eqTrans ((qmul_zero_left _).eqSymm.eqTrans (qmul_congr hcId.eqSymm (.eqRefl _))))
  have hId := (rightMap_id_left_at X' N N i j hi hj).eqTrans
    ((recode_eq _ (canonical_at (SpreadCodedMatrixAlgebra.matScale_canonical wi X N N) hi hj)).eqTrans
      (matScale_at wi X N N i j hi hj))
  exact (h1.eqTrans (hEqSum.eqTrans h2.eqSymm)).eqTrans hId

theorem rightMap_diagSplit_right_at (a b d k X N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      cell (rightMap X (diagSplit a b d k N) N N N) i j ≐
        qmul (cell X i j) (splitDiagVal a b d k j) := by
  let D := diagSplit a b d k N
  let wj := splitDiagVal a b d k j
  let X' := matScale wj X N N
  have h1 := right_map_cell X D N N N i j hi hj
  have h2 := right_map_cell X' (matId N) N N N i j hi hj
  have hEqSum : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum scalarBody N (scalarData X D i j) ≐
        GaussianRationalFiniteSum.sum scalarBody N (scalarData X' (matId N) i j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody N
      (scalarData X D i j) (scalarData X' (matId N) i j) ?_
    unfold GaussianRationalFiniteSum.termsEqual
    dsimp only [D, X', wj]
    ipra_enter [ht] with [hi, hj] using [subst_scalarData, subst_diagSplit, subst_matId,
      subst_matScale, subst_splitDiagVal]
    let a' := Syn.shift a
    let b' := Syn.shift b
    let d' := Syn.shift d
    let k' := Syn.shift k
    let N' := Syn.shift N
    refine (scalar_body_at _ _ _ _ (var 0)).eqTrans
      (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ (var 0)).eqSymm)
    refine .orE (eq_or_ne (var 0) (Syn.shift j)) ?_ ?_
    · have hcD := (diagSplit_at a' b' d' k' N' (var 0) (Syn.shift j) ht.wk hj.wk).eqTrans
        ((splitDiagEntry_eq a' b' d' k' (var 0) (Syn.shift j) Prf.hyp0).eqTrans
          (splitDiagVal_congr_idx a' b' d' k' Prf.hyp0))
      have hcId := (matId_at N' (var 0) (Syn.shift j) ht.wk hj.wk).eqTrans
        (delta_equal _ _ Prf.hyp0)
      have hcX' := matScale_at (splitDiagVal a' b' d' k' (Syn.shift j))
        (Syn.shift X) N' N' (Syn.shift i) (var 0)
        (hi.wk (ψ := var 0 ≐ Syn.shift j)) (ht.wk (ψ := var 0 ≐ Syn.shift j))
      exact (qmul_congr (.eqRefl _) hcD).eqTrans
        ((qmul_commutative _ _).eqTrans
          ((qmul_one_right_of_qmul _ _).eqSymm.eqTrans (qmul_congr hcX'.eqSymm hcId.eqSymm)))
    · have hcD := (diagSplit_at a' b' d' k' N' (var 0) (Syn.shift j) ht.wk hj.wk).eqTrans
        (splitDiagEntry_ne a' b' d' k' (var 0) (Syn.shift j) Prf.hyp0)
      have hcId := (matId_at N' (var 0) (Syn.shift j) ht.wk hj.wk).eqTrans
        (delta_unequal _ _ Prf.hyp0)
      exact (qmul_congr (.eqRefl _) hcD).eqTrans
        ((qmul_zero_right _).eqTrans
          ((qmul_zero_right _).eqSymm.eqTrans (qmul_congr (.eqRefl _) hcId.eqSymm)))
  have hId := (rightMap_id_right_at X' N N i j hi hj).eqTrans
    ((recode_eq _ (canonical_at (SpreadCodedMatrixAlgebra.matScale_canonical wj X N N) hi hj)).eqTrans
      ((matScale_at wj X N N i j hi hj).eqTrans (qmul_commutative _ _)))
  exact (h1.eqTrans (hEqSum.eqTrans h2.eqSymm)).eqTrans hId

theorem pull_diagSplit_at {G a b d k N i j : PTm n}
    (ha : Γ ⊢[PRAAx] point a ≐ a) (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hd : Γ ⊢[PRAAx] point d ≐ d)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      cell (pull G (diagSplit a b d k N) N) i j ≐
        qmul (splitDiagVal a b d k i) (qmul (cell G i j) (splitDiagVal a b d k j)) := by
  let D := diagSplit a b d k N
  have hAdj := read (post (rightMap G D N N N) N (adjoint_diagSplit a b d k N)) hi hj
  have hLeft := rightMap_diagSplit_left_at (point a) (point b) (point d) k (rightMap G D N N N) N i j hi hj
  have hVal := splitDiagVal_congr_args ha hb hd k i
  have hRight := rightMap_diagSplit_right_at a b d k G N i j hi hj
  exact (hAdj.eqTrans hLeft).eqTrans (qmul_congr hVal hRight)

/-! ## Prime Scaling and Split `p`-Neighbor Block Integrality -/

private noncomputable def scaledQuot (p x : PTm n) : ZT n :=
  let qn := quo (zabs (numeratorOf x)) p
  ⟨RationalArithmetic.select (sg (monus (numeratorOf x).pos (numeratorOf x).neg)) zero qn,
   RationalArithmetic.select (sg (monus (numeratorOf x).pos (numeratorOf x).neg)) qn zero⟩

private theorem sDivisible_scaledQuot {p k x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] sDivisible p (succ k) x) :
    Γ ⊢[PRAAx]
      ZT.eq (numeratorOf x) (ZT.ofNat p * scaledQuot p x) ⋏
      dvd (pw p k) (zabs (scaledQuot p x)) := by
  let a := numeratorOf x
  let qn := quo (zabs a) p
  have hpPos : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le hp.andE₁
  have hkPos : Γ ⊢[PRAAx] pw p k ≐ succ (pred (pw p k)) := pw_pos' hpPos k
  have hpkPos : Γ ⊢[PRAAx] pw p (succ k) ≐ succ (pred (pw p (succ k))) := pw_pos' hpPos (succ k)
  have hpkDiv := (Prf.andE₁ (div_mod_at (x := zabs a) hpkPos)).eqTrans
    ((congrAdd (.eqRefl _) hx.andE₂).eqTrans (add_zero _))
  have hpkEq : Γ ⊢[PRAAx] zabs a ≐ p * (pw p k * quo (zabs a) (pw p (succ k))) :=
    hpkDiv.eqTrans ((congrMul (pw_succ p k) (.eqRefl _)).eqTrans (by ipra_ring))
  have hpDvd : Γ ⊢[PRAAx] dvd p (zabs a) := dvd_of_eq' hpPos hpkEq
  have hpDiv : Γ ⊢[PRAAx] zabs a ≐ p * qn :=
    (Prf.andE₁ (div_mod_at (x := zabs a) hpPos)).eqTrans ((congrAdd (.eqRefl _) hpDvd).eqTrans (add_zero _))
  have hqnDvd : Γ ⊢[PRAAx] dvd (pw p k) qn :=
    dvd_of_eq' hkPos (Common.mul_cancel_eq hpPos (hpDiv.eqSymm.eqTrans hpkEq))
  refine .orE (lt_or_le a.neg a.pos) ?_ ?_
  · have hSg : (lt a.neg a.pos :: Γ) ⊢[PRAAx] sg (monus a.pos a.neg) ≐ one := sg_lt Prf.hyp0
    have hPos : (lt a.neg a.pos :: Γ) ⊢[PRAAx] (scaledQuot p x).pos ≐ qn :=
      RationalArithmetic.select_one _ _ _ hSg
    have hNeg : (lt a.neg a.pos :: Γ) ⊢[PRAAx] (scaledQuot p x).neg ≐ zero :=
      RationalArithmetic.select_one _ _ _ hSg
    have hLe : (lt a.neg a.pos :: Γ) ⊢[PRAAx] le a.neg a.pos := le_of_lt Prf.hyp0
    have hAbsA : (lt a.neg a.pos :: Γ) ⊢[PRAAx] monus a.pos a.neg ≐ p * qn :=
      ((congrAdd (.eqRefl (monus a.pos a.neg)) hLe).eqTrans (add_zero _)).eqSymm.eqTrans hpDiv.wk
    have hAddA : (lt a.neg a.pos :: Γ) ⊢[PRAAx] a.pos ≐ a.neg + p * qn :=
      (eq_add_of_le hLe).eqTrans (congrAdd (.eqRefl _) hAbsA)
    have hZeq : (lt a.neg a.pos :: Γ) ⊢[PRAAx] ZT.eq a (ZT.ofNat p * scaledQuot p x) := by
      apply ZT.derive
      have ep := natEq hPos
      have en := natEq hNeg
      have ea := natEq hAddA
      simp only [ZT.toZ_mul, ZT.toZ_ofNat]
      simp only [ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_zero, map_add, map_mul, map_zero] at ep en ea ⊢
      linear_combination ea + Groth.ι (IPRA.Q.mk _ p) * (en - ep)
    have hAbsQ : (lt a.neg a.pos :: Γ) ⊢[PRAAx] zabs (scaledQuot p x) ≐ qn :=
      (congrAdd (congrMonus hPos hNeg) (congrMonus hNeg hPos)).eqTrans
        ((congrAdd (monus_zero qn) (zero_monus qn)).eqTrans (add_zero qn))
    exact .andI hZeq (dvd_congr hAbsQ.eqSymm hqnDvd.wk)
  · have hSg : (le a.pos a.neg :: Γ) ⊢[PRAAx] sg (monus a.pos a.neg) ≐ zero := sg_le Prf.hyp0
    have hPos : (le a.pos a.neg :: Γ) ⊢[PRAAx] (scaledQuot p x).pos ≐ zero :=
      RationalArithmetic.select_zero _ _ _ hSg
    have hNeg : (le a.pos a.neg :: Γ) ⊢[PRAAx] (scaledQuot p x).neg ≐ qn :=
      RationalArithmetic.select_zero _ _ _ hSg
    have hAbsA : (le a.pos a.neg :: Γ) ⊢[PRAAx] monus a.neg a.pos ≐ p * qn :=
      ((congrAdd (Prf.hyp0 : (le a.pos a.neg :: Γ) ⊢[PRAAx] le a.pos a.neg)
        (.eqRefl (monus a.neg a.pos))).eqTrans (zero_add _)).eqSymm.eqTrans hpDiv.wk
    have hAddA : (le a.pos a.neg :: Γ) ⊢[PRAAx] a.neg ≐ a.pos + p * qn :=
      (eq_add_of_le Prf.hyp0).eqTrans (congrAdd (.eqRefl _) hAbsA)
    have hZeq : (le a.pos a.neg :: Γ) ⊢[PRAAx] ZT.eq a (ZT.ofNat p * scaledQuot p x) := by
      apply ZT.derive
      have ep := natEq hPos
      have en := natEq hNeg
      have ea := natEq hAddA
      simp only [ZT.toZ_mul, ZT.toZ_ofNat]
      simp only [ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_zero, map_add, map_mul, map_zero] at ep en ea ⊢
      linear_combination -ea + Groth.ι (IPRA.Q.mk _ p) * (en - ep)
    have hAbsQ : (le a.pos a.neg :: Γ) ⊢[PRAAx] zabs (scaledQuot p x) ≐ qn :=
      (congrAdd (congrMonus hPos hNeg) (congrMonus hNeg hPos)).eqTrans
        ((congrAdd (zero_monus qn) (monus_zero qn)).eqTrans (zero_add qn))
    exact .andI hZeq (dvd_congr hAbsQ.eqSymm hqnDvd.wk)

theorem qDivisible_mul_inv_prime {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p (succ k) q) :
    Γ ⊢[PRAAx] qDivisible p k (qmul (ofGaussian oneCode p) q) := by
  let x := fstT q
  let y := sndT q
  let D₁ := denominatorOf x
  let D₂ := denominatorOf y
  let D := D₁ * D₂
  let invP := ofGaussian oneCode p
  let b₁ := scaledQuot p x
  let b₂ := scaledQuot p y
  let b := code (b₁ * ZT.ofNat D₂) (b₂ * ZT.ofNat D₁)
  have hpPos := Common.pos_of_two_le hp.andE₁
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hkPos : Γ ⊢[PRAAx] pw p k ≐ succ (pred (pw p k)) := pw_pos' hpPos k
  have hD₁ : Γ ⊢[PRAAx] le one D₁ := denominator_positive x
  have hD₂ : Γ ⊢[PRAAx] le one D₂ := denominator_positive y
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hD₁ hD₂
  have hndD : Γ ⊢[PRAAx] neg (dvd p D) :=
    .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (.impE hq.andE₁.andE₁.wk.wk Prf.hyp0)
      (.impE hq.andE₂.andE₁.wk.wk Prf.hyp0))
  have hs1 := sDivisible_scaledQuot hp hq.andE₁
  have hs2 := sDivisible_scaledQuot hp hq.andE₂
  have hrep_inv : Γ ⊢[PRAAx] represents invP oneCode p := ofGaussian_represents oneCode p hp1
  have hrep_q : Γ ⊢[PRAAx] represents q (code (numeratorOf x * ZT.ofNat D₂) (numeratorOf y * ZT.ofNat D₁)) D := by
    refine .andI ?_ ?_
    · apply ZT.derive
      dsimp only [D, D₁, D₂, x, y]
      simp only [eval_re_code, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      ring
    · apply ZT.derive
      dsimp only [D, D₁, D₂, x, y]
      simp only [eval_im_code, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      ring
  have hProd := qmul_represents invP q oneCode _ p D hp1 hD hrep_inv hrep_q
  have hScaleEq : Γ ⊢[PRAAx]
      equal (ComplexLogarithmRemainder.mul oneCode (code (numeratorOf x * ZT.ofNat D₂) (numeratorOf y * ZT.ofNat D₁)))
        (scale p b) := by
    apply equal_of_values
    · have ex := ZT.toZ_eq hs1.andE₁
      dsimp only [b, b₁, x]
      simp only [ZT.toZ_mul, ZT.toZ_ofNat] at ex
      simp only [re_mul, re_one, im_one, re_scale, eval_re_code, eval_im_code, ZT.toZ_mul, ZT.toZ_ofNat]
      linear_combination ex * Groth.ι (IPRA.Q.mk Γ D₂)
    · have ey := ZT.toZ_eq hs2.andE₁
      dsimp only [b, b₂, y]
      simp only [ZT.toZ_mul, ZT.toZ_ofNat] at ey
      simp only [im_mul, re_one, im_one, im_scale, eval_re_code, eval_im_code, ZT.toZ_mul, ZT.toZ_ofNat]
      linear_combination ey * Groth.ι (IPRA.Q.mk Γ D₁)
  have hRepScaled := represents_congr (.eqRefl (qmul invP q)) hScaleEq (.eqRefl (p * D)) hProd
  have hRepFinal : Γ ⊢[PRAAx] represents (qmul invP q) b D := by
    refine .andI ?_ ?_
    · apply positive_integer_cancel p _ _ hp1
      have eh := ZT.toZ_eq (hRepScaled.andE₁)
      apply ZT.derive
      simp only [re_scale, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at eh ⊢
      linear_combination eh
    · apply positive_integer_cancel p _ _ hp1
      have eh := ZT.toZ_eq (hRepScaled.andE₂)
      apply ZT.derive
      simp only [im_scale, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at eh ⊢
      linear_combination eh
  have hDvdRe : Γ ⊢[PRAAx] dvd (pw p k) (zabs (re b)) := by
    have hz : Γ ⊢[PRAAx] zabs (re b) ≐ zabs b₁ * D₂ :=
      (zabs_congr (ComplexLogarithmRemainder.eval_re_code (Γ := Γ) _ _)).eqTrans
        ((Foundations.GapDecision.zabs_mul b₁ (ZT.ofNat D₂)).eqTrans
          (congrMul (.eqRefl _) (zabs_ofNat D₂)))
    have hq1 : Γ ⊢[PRAAx] zabs b₁ ≐ pw p k * quo (zabs b₁) (pw p k) :=
      (Prf.andE₁ (div_mod_at (x := zabs b₁) hkPos)).eqTrans
        ((congrAdd (.eqRefl _) hs1.andE₂).eqTrans (add_zero _))
    exact dvd_of_eq' hkPos ((hz.eqTrans (congrMul hq1 (.eqRefl D₂))).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] (pw p k * quo (zabs b₁) (pw p k)) * D₂ ≐
        pw p k * (quo (zabs b₁) (pw p k) * D₂)))
  have hDvdIm : Γ ⊢[PRAAx] dvd (pw p k) (zabs (im b)) := by
    have hz : Γ ⊢[PRAAx] zabs (im b) ≐ zabs b₂ * D₁ :=
      (zabs_congr (ComplexLogarithmRemainder.eval_im_code (Γ := Γ) _ _)).eqTrans
        ((Foundations.GapDecision.zabs_mul b₂ (ZT.ofNat D₁)).eqTrans
          (congrMul (.eqRefl _) (zabs_ofNat D₁)))
    have hq2 : Γ ⊢[PRAAx] zabs b₂ ≐ pw p k * quo (zabs b₂) (pw p k) :=
      (Prf.andE₁ (div_mod_at (x := zabs b₂) hkPos)).eqTrans
        ((congrAdd (.eqRefl _) hs2.andE₂).eqTrans (add_zero _))
    exact dvd_of_eq' hkPos ((hz.eqTrans (congrMul hq2 (.eqRefl D₁))).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] (pw p k * quo (zabs b₂) (pw p k)) * D₁ ≐
        pw p k * (quo (zabs b₂) (pw p k) * D₁)))
  exact qDivisible_of_represents hp (qmul_canonical _ _) hD hndD hDvdRe hDvdIm hRepFinal

theorem qDivisible_naturalPoint_prime {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qDivisible p one (naturalPoint p) := by
  have hpPos := Common.pos_of_two_le hp.andE₁
  have hreEq : Γ ⊢[PRAAx] zabs (re (scale p oneCode)) ≐ p :=
    (zabs_congr (ZT.toZ_eq (ZT.derive (by
      simp [scale, oneCode, eval_re_code, ZT.toZ_mul, ZT.toZ_ofNat])))).eqTrans
      (zabs_ofNat p)
  have himEq : Γ ⊢[PRAAx] zabs (im (scale p oneCode)) ≐ zero :=
    (zabs_congr (ZT.toZ_eq (ZT.derive (by
      simp [scale, oneCode, eval_im_code, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero])))).eqTrans
      (zabs_ofNat zero)
  have hre : Γ ⊢[PRAAx] dvd (pw p one) (zabs (re (scale p oneCode))) :=
    dvd_of_eq' (pw_pos' hpPos one)
      (hreEq.eqTrans ((pw_one p).eqSymm.eqTrans (by ipra_ring : Γ ⊢[PRAAx] pw p one ≐ pw p one * one)))
  have him : Γ ⊢[PRAAx] dvd (pw p one) (zabs (im (scale p oneCode))) :=
    dvd_of_eq' (pw_pos' hpPos one) (himEq.eqTrans (by ipra_ring : Γ ⊢[PRAAx] zero ≐ pw p one * zero))
  exact qDivisible_of_represents hp (ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
    (not_dvd_one hp.andE₁) hre him (natural_point_represents p)

theorem qDivisible_mul_prime {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) :
    Γ ⊢[PRAAx] qDivisible p (succ k) (qmul (naturalPoint p) q) :=
  qDivisible_congr_exp p _ (by ipra_ring : Γ ⊢[PRAAx] one + k ≐ succ k)
    (qDivisible_qmul hp (qDivisible_naturalPoint_prime hp) hq)

private theorem point_naturalPoint (p : PTm n) :
    Γ ⊢[PRAAx] point (naturalPoint p) ≐ naturalPoint p := by
  have hr := natural_point_represents (Γ := Γ) p
  refine canonical_unique _ _ _ one (point_canonical _) (ofGaussian_canonical _ _ (le_refl one))
    (le_refl one) (represents_congr (.eqRefl _) ?_ (.eqRefl _) (point_represents _ _ _ (le_refl one) hr)) hr
  apply equal_of_values <;> simp only [re_conjugate, im_conjugate, im_scale, im_one]
  ring

private theorem point_inv_prime {p : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] point (ofGaussian oneCode p) ≐ ofGaussian oneCode p := by
  have hr := ofGaussian_represents (Γ := Γ) (oneCode : PTm n) p hp
  refine canonical_unique _ _ _ p (point_canonical _) (ofGaussian_canonical _ _ hp) hp
    (represents_congr (.eqRefl _) ?_ (.eqRefl _) (point_represents _ _ _ hp hr)) hr
  apply equal_of_values <;> simp only [re_conjugate, im_conjugate, im_one]
  ring

def splitBlockRow (p k G N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    (qIntegral (Syn.shift p) (cell (Syn.shift G) (Syn.shift i) (var 0)) ⋏
     (((le (Syn.shift k) (Syn.shift i) ⋏ lt (Syn.shift i) (Syn.shift k + Syn.shift k)) ⟶
        qDivisible (Syn.shift p) one (cell (Syn.shift G) (Syn.shift i) (var 0))) ⋏
      (((le (Syn.shift k) (var 0) ⋏ lt (var 0) (Syn.shift k + Syn.shift k)) ⟶
        qDivisible (Syn.shift p) one (cell (Syn.shift G) (Syn.shift i) (var 0))) ⋏
       ((le (Syn.shift k) (Syn.shift i) ⋏ lt (Syn.shift i) (Syn.shift k + Syn.shift k)) ⟶
        (le (Syn.shift k) (var 0) ⋏ lt (var 0) (Syn.shift k + Syn.shift k)) ⟶
        qDivisible (Syn.shift p) two (cell (Syn.shift G) (Syn.shift i) (var 0)))))))

def splitNeighborForm (p k G N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    splitBlockRow (Syn.shift p) (Syn.shift k) (Syn.shift G) (Syn.shift N) (var 0))

ipra_subst splitBlockRow [Syn.subst_shift, Syn.shift_subst, subst_qIntegral, subst_qDivisible, subst_cell]
ipra_subst splitNeighborForm [Syn.subst_shift, Syn.shift_subst, subst_splitBlockRow]

private theorem splitBlockRow_at {p k G N i j : PTm n}
    (h : Γ ⊢[PRAAx] splitNeighborForm p k G N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      qIntegral p (cell G i j) ⋏
      (((le k i ⋏ lt i (k + k)) ⟶ qDivisible p one (cell G i j)) ⋏
       (((le k j ⋏ lt j (k + k)) ⟶ qDivisible p one (cell G i j)) ⋏
        ((le k i ⋏ lt i (k + k)) ⟶ (le k j ⋏ lt j (k + k)) ⟶ qDivisible p two (cell G i j)))) := by
  have r : Γ ⊢[PRAAx] splitBlockRow p k G N i := by
    ipra_elim h at i with [hi] using [splitNeighborForm, subst_splitBlockRow]
  ipra_elim r at j with [hj] using [splitBlockRow, subst_qIntegral, subst_qDivisible, subst_cell]

theorem coded_split_neighbor {p k G N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hG : Γ ⊢[PRAAx] splitNeighborForm p k G N) :
    Γ ⊢[PRAAx]
      matIntegral p (pull G (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N) N N := by
  unfold matIntegral matDivisible SpreadCodedPAdicIntegrality.matDivisibleRow
  ipra_enter [hi, hj] with [hp, hG]
    using [subst_prime, subst_splitNeighborForm, subst_pull, subst_diagSplit,
      GaussianRationalNaturalScale.subst_naturalPoint, subst_qone]
  let p' := Syn.shift (Syn.shift p)
  let k' := Syn.shift (Syn.shift k)
  let G' := Syn.shift (Syn.shift G)
  let a' := naturalPoint p'
  let b' := ofGaussian oneCode p'
  let d' := (qone : PTm (n + 1 + 1))
  let g := cell G' (var 1) (var 0)
  have hBlk := splitBlockRow_at hG hi hj
  let Δ := lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift N)) ::
    Γ.map (Fm.shift ∘ Fm.shift)
  have hPull := pull_diagSplit_at (G := G') (k := k')
    (point_naturalPoint p')
    (point_inv_prime (le_trans (le_succ_self one) hp.andE₁))
    point_one hi hj
  have hMidMulY : Δ ⊢[PRAAx]
      qIntegral p' (qmul g (splitDiagVal a' b' d' k' (var 0))) ⋏
      ((le k' (var 1) ⋏ lt (var 1) (k' + k')) ⟶
        qDivisible p' one (qmul g (splitDiagVal a' b' d' k' (var 0)))) := by
    refine .orE (lt_or_le (var 0) k') ?_ ?_
    · have hw : (lt (var 0) k' :: Δ) ⊢[PRAAx] splitDiagVal a' b' d' k' (var 0) ≐ a' :=
        splitDiagVal_lt a' b' d' k' (var 0) Prf.hyp0
      have hMul1 := (qmul_congr (.eqRefl g) hw).eqTrans (qmul_commutative g a')
      refine .andI
        (qDivisible_congr _ _ hMul1.eqSymm
          (qDivisible_mono hp.wk (zero_le one) (qDivisible_mul_prime hp.wk hBlk.andE₁.wk)))
        (.impI (qDivisible_congr _ _ hMul1.eqSymm.wk
          (qDivisible_mono hp.wk.wk (le_succ_self one)
            (qDivisible_mul_prime hp.wk.wk (.impE hBlk.andE₂.andE₁.wk.wk Prf.hyp0)))))
    · refine .orE (lt_or_le (var 0) (k' + k')) ?_ ?_
      · have hRangeJ : (lt (var 0) (k' + k') :: le k' (var 0) :: Δ) ⊢[PRAAx]
            le k' (var 0) ⋏ lt (var 0) (k' + k') := .andI Prf.hyp1 Prf.hyp0
        have hw : (lt (var 0) (k' + k') :: le k' (var 0) :: Δ) ⊢[PRAAx]
            splitDiagVal a' b' d' k' (var 0) ≐ b' :=
          splitDiagVal_mid a' b' d' k' (var 0) Prf.hyp1 Prf.hyp0
        have hMul2 := (qmul_congr (.eqRefl g) hw).eqTrans (qmul_commutative g b')
        have hIntY := qDivisible_mul_inv_prime hp.wk.wk (.impE hBlk.andE₂.andE₂.andE₁.wk.wk hRangeJ)
        refine .andI (qDivisible_congr _ _ hMul2.eqSymm hIntY) (.impI ?_)
        have hDiv2 := Prf.impE (Prf.impE hBlk.andE₂.andE₂.andE₂.wk.wk.wk Prf.hyp0) hRangeJ.wk
        exact qDivisible_congr _ _ hMul2.eqSymm.wk (qDivisible_mul_inv_prime hp.wk.wk.wk hDiv2)
      · have hw : (le (k' + k') (var 0) :: le k' (var 0) :: Δ) ⊢[PRAAx]
            splitDiagVal a' b' d' k' (var 0) ≐ d' :=
          splitDiagVal_tail a' b' d' k' (var 0) Prf.hyp0
        have hMul3 := qmul_congr (.eqRefl g) hw
        refine .andI
          (qDivisible_congr _ _ hMul3.eqSymm
            (qDivisible_congr_exp p' _ (add_zero zero)
              (qDivisible_qmul hp.wk.wk hBlk.andE₁.wk.wk (qIntegral_qone p' hp.wk.wk))))
          (.impI (qDivisible_congr _ _ hMul3.eqSymm.wk
            (qDivisible_congr_exp p' _ (add_zero one)
              (qDivisible_qmul hp.wk.wk.wk (.impE hBlk.andE₂.andE₁.wk.wk.wk Prf.hyp0)
                (qIntegral_qone p' hp.wk.wk.wk)))))
  let m := qmul g (splitDiagVal a' b' d' k' (var 0))
  refine qDivisible_congr _ _ hPull.eqSymm ?_
  refine .orE (lt_or_le (var 1) k') ?_ ?_
  · have hw : (lt (var 1) k' :: Δ) ⊢[PRAAx] splitDiagVal a' b' d' k' (var 1) ≐ a' :=
      splitDiagVal_lt a' b' d' k' (var 1) Prf.hyp0
    have hMul := qmul_congr hw (.eqRefl m)
    exact qDivisible_congr _ _ hMul.eqSymm
      (qDivisible_mono hp.wk (zero_le one) (qDivisible_mul_prime hp.wk hMidMulY.andE₁.wk))
  · refine .orE (lt_or_le (var 1) (k' + k')) ?_ ?_
    · have hw : (lt (var 1) (k' + k') :: le k' (var 1) :: Δ) ⊢[PRAAx]
          splitDiagVal a' b' d' k' (var 1) ≐ b' :=
        splitDiagVal_mid a' b' d' k' (var 1) Prf.hyp1 Prf.hyp0
      have hMul := qmul_congr hw (.eqRefl m)
      exact qDivisible_congr _ _ hMul.eqSymm
        (qDivisible_mul_inv_prime hp.wk.wk (.impE hMidMulY.andE₂.wk.wk (.andI Prf.hyp1 Prf.hyp0)))
    · have hw : (le (k' + k') (var 1) :: le k' (var 1) :: Δ) ⊢[PRAAx]
          splitDiagVal a' b' d' k' (var 1) ≐ d' :=
        splitDiagVal_tail a' b' d' k' (var 1) Prf.hyp0
      have hMul := qmul_congr hw (.eqRefl m)
      exact qDivisible_congr _ _ hMul.eqSymm
        (qDivisible_congr_exp p' _ (add_zero zero)
          (qDivisible_qmul hp.wk.wk (qIntegral_qone p' hp.wk.wk) hMidMulY.andE₁.wk.wk))

#print axioms coded_gram_entry_bound
#print axioms coded_isometry_zero_of_zero_diag
#print axioms coded_commute_of_two_forms
#print axioms coded_split_neighbor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedLatticeGeometry
