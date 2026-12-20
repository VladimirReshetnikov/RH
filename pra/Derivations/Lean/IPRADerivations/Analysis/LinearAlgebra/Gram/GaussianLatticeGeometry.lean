import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianSplitNeighborIntegrality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixQuotient
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots

/-!
# Coded Lattice Geometry, Two-Form Commutation, and Split Diagonal Neighbors

Develops variable-rank `N` coded lattice geometry tools on top of `SpreadCodedMatrixAlgebra`,
`SpreadPairingPositive`, and `SpreadCodedPAdicIntegrality`:
1. Diagonal Gram dominance (`coded_gram_entry_bound`), isometry entry bound, and vanishing of
   isometric entries above a zero Gram diagonal (`coded_isometry_zero_of_zero_diag`).
2. Commutation of trace-form operators preserving two bilinear forms `(G, H)` (`coded_commute_of_two_forms`)
   and algebraic closure under products, sums, differences, and scalar multiples (`coded_trace_family_commute`).
3. Imports diagonal split neighbor matrices `diagSplit a b d k N` and entrywise `p`-integrality under
   block `p`-divisibility for split Kneser `p`-neighbors (`coded_split_neighbor`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedLatticeGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive positive_integer_cancel)
open RationalRepresentations (represents_self)
open RationalGaussianEmbedding (embed embed_negative scalar_recode_represents)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_sum
  positiveTerms positive_term natural_representation numerator)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalHorner (qzero qadd qmul subst_qzero subst_qadd subst_qmul)
open GaussianRationalSyntheticDivision (qone qzero_add qadd_congr qmul_congr qsub_congr subst_qone)
open GaussianRationalMetric (qnegative qnegative_canonical qsub qnormSq qnormSq_represents)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode recode_canonical recode_represents subst_recode)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalFiniteRoots (canonical_zero_of_represented_norm_zero)
open ComplexLogarithmRemainder (normSq)
open GaussianDominantPairAlgebra (scalar_representation_cross)
open LeanProofs.IPRA.Analysis.QSumTactics (qsum_split_of_le)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open GaussianScalarColumnSelection (cell_congr)
open SpreadOrthogonalProjector (adjoint gram adjoint_at subst_adjoint)
open SpreadMatrixTrace (same row chain pre post flip read assoc star reverse_product subst_same)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId matAdd_congr matSub_congr matScale_congr matId_at rightMap_canonical
   canonicalCells canonical_of_same same_refl rightMap_id_left rightMap_scale_left rightMap_scale_right
   rightMap_add_left rightMap_add_right rightMap_sub_left rightMap_sub_right adjoint_id matScale_one
   subst_matId subst_matScale subst_matAdd subst_matSub subst_canonicalCells)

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
  refine ipra_chain chain [?_, rightMap_scale_left δ (matId N) X N N N,
    matScale_congr (.eqRefl δ) (rightMap_id_left X N N hXcan)]
  ipra_gauss_mat_mul [hVstarUstar, hAG]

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
  have hSide : Γ ⊢[PRAAx]
      same (rightMap Ustar (rightMap G (rightMap U T N N N) N N N) N N N)
        (rightMap Ustar (rightMap G (rightMap T U N N N) N N N) N N N) N N := by
    refine ipra_chain chain [?_, hGAH, flip (matScale_congr (.eqRefl δ) hH),
      flip (rightMap_scale_right δ Ustar (rightMap H U N N N) N N N),
      flip (pre Ustar N (rightMap_scale_left δ H U N N N)), ?_]
    · unfold pull at hG
      unfold Ustar
      ipra_gauss_mat_mul [hG]
    · ipra_gauss_mat_mul [hGAH]
  have hMid := pre (rightMap A (adjoint V N N) N N N) N hSide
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
  ipra_gauss_mat_mul [h1, h2]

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

#print axioms coded_gram_entry_bound
#print axioms coded_isometry_zero_of_zero_diag
#print axioms coded_commute_of_two_forms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedLatticeGeometry
