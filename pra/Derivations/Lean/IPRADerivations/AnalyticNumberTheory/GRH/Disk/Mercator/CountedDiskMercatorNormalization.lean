import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeRemainderPolynomial
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # The normalized counted-disk remainder uses the same affine factors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (qadd qmul qzero evaluate subst_qzero)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qsub_congr qzero_add canonicalCoefficients)
open GaussianRationalMetric (qsub qnegative subst_qsub qnegative_canonical)
open GaussianRationalFiniteProduct (qprod product_split product_congr_bounded offset_at)
open GaussianRationalProductAlgebra (multiplyBody product_multiply)
open CountedDiskBlaschkeFactorization
  (linearBody linear_at linearProduct denominatorBody denominator_at denominatorProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer denominator_buffer)
open CountedDiskMercatorSchedule (slopes selected_slope_at outside_slope_at outsideRoots subst_slopes)
open CountedDiskMercatorFactor
  (chartPoint selectedSlope selected_affine outsideSlope outside_affine)
open CountedDiskRationalBlaschke (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_chartPoint' {m : ℕ} (σ : Fin n → PTm m) (z : PTm n) :
    Syn.subst σ (chartPoint z) = chartPoint (Syn.subst σ z) := by
  simp [chartPoint, CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

def affine (s z : PTm n) : PTm n := qadd qone (qmul s z)

ipra_subst affine

def affineBody : PTm 2 := affine (entry (fstT (var 1)) (var 0)) (sndT (var 1))

theorem affine_at (S z i : PTm n) : Γ ⊢[PRAAx] inst2 affineBody i (pairT S z) ≐ affine (entry S i) z := by
  simp only [inst2, affineBody, subst_affine, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (affine (var 0) (var 1) : PTm 2)
    with [entry_congr (fst_pair S z) (.eqRefl i), snd_pair S z]

def affineProduct (R U z : PTm n) : PTm n :=
  qprod affineBody (length R+length U) (pairT (slopes R U) z)

def outsideBody : PTm 2 := affine (outsideSlope (entry (fstT (var 1)) (var 0))) (sndT (var 1))

theorem outside_at (U z i : PTm n) : Γ ⊢[PRAAx] inst2 outsideBody i (pairT U z) ≐ affine (outsideSlope (entry U i)) z := by
  have substitution {m : ℕ} (σ : Fin 2 → PTm m) (a : PTm 2) :
      Syn.subst σ (outsideSlope a) = outsideSlope (Syn.subst σ a) := by
    simp [outsideSlope, CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
      GaussianDominantPairAlgebra.radiusNumerator]
  simp only [inst2, outsideBody, subst_affine, substitution, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold outsideSlope
  ipra_congr (affine (qnegative (qmul CountedDiskMercatorFactor.circleRadius
      (GaussianRationalReciprocal.reciprocal (var 0)))) (var 1) : PTm 2)
    with [entry_congr (fst_pair U z) (.eqRefl i), snd_pair U z]
    using [CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
      GaussianDominantPairAlgebra.radiusNumerator]

def outsideProduct (U z : PTm n) : PTm n := qprod outsideBody (length U) (pairT U z)

theorem product_by_root_lists (R U z : PTm n) : Γ ⊢[PRAAx]
    affineProduct R U z ≐ qmul (denominatorProduct R (length R) (chartPoint z)) (outsideProduct U z) := by
  let S := slopes R U
  let x := pairT S z
  have left : Γ ⊢[PRAAx] qprod affineBody (length R) x ≐ denominatorProduct R (length R) (chartPoint z) := by
    refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [x, S, subst_length, subst_pairT, subst_slopes, subst_chartPoint']
    refine (affine_at _ _ _).eqTrans (Prf.eqTrans
      (by ipra_congr (affine (var 0) (var 1) : PTm 2) with [selected_slope_at _ _ _ hi, .eqRefl _] :
        _ ⊢[PRAAx] affine _ _ ≐ affine (selectedSlope _) _)
      ((selected_affine _ _).eqTrans (denominator_at _ _ _).eqSymm))
  have right : Γ ⊢[PRAAx] qprod (offB affineBody) (length U) (pairT (length R) x) ≐ outsideProduct U z := by
    refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [x, S, subst_length, subst_pairT, subst_slopes]
    have slot := outside_slope_at (Syn.shift R) (Syn.shift U) (length (Syn.shift R) + var 0)
      (le_add_right _ _) (LeanProofs.IPRA.Foundations.SequenceComposition.add_lt_left _ hi)
    have slope : (lt (var 0) (length (Syn.shift U)) :: Γ.map Fm.shift) ⊢[PRAAx]
        entry (slopes (Syn.shift R) (Syn.shift U)) (length (Syn.shift R) + var 0) ≐
        outsideSlope (entry (Syn.shift U) (var 0)) := by
      refine slot.eqTrans ?_
      ipra_congr (outsideSlope (var 0) : PTm 1) with [entry_congr (.eqRefl _) (add_monus' _ _)]
        using [outsideSlope, CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
          GaussianDominantPairAlgebra.radiusNumerator]
    refine (offset_at affineBody (length (Syn.shift R)) (var 0) _).eqTrans
      ((affine_at _ _ _).eqTrans (Prf.eqTrans ?_ (outside_at _ _ _).eqSymm))
    dsimp only [Syn.shift] at slope ⊢
    ipra_congr (affine (var 0) (var 1) : PTm 2) with [slope, .eqRefl _]
  exact (product_split affineBody (length R) (length U) x).eqTrans (qmul_congr left right)

def centerBody : PTm 2 := qsub qzero (entry (fstT (var 1)) (var 0))

theorem center_at (U z i : PTm n) : Γ ⊢[PRAAx]
    inst2 centerBody i (pairT U z) ≐ qsub qzero (entry U i) := by
  simp only [inst2, centerBody, subst_qsub, subst_qzero, subst_entry, subst_fstT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qsub_congr (.eqRefl _) (entry_congr (fst_pair U z) (.eqRefl _))

/-- Extract the center constant from each actual outside linear factor. -/
theorem outside_linear_product (U z : PTm n) (hU : Γ ⊢[PRAAx] outsideRoots U)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients U) : Γ ⊢[PRAAx]
    linearProduct U (length U) (chartPoint z) ≐
      qmul (linearProduct U (length U) qzero) (outsideProduct U z) := by
  let x := pairT U z
  have factored : Γ ⊢[PRAAx] qprod linearBody (length U) (pairT U (chartPoint z)) ≐
      qprod (multiplyBody centerBody outsideBody) (length U) x := by
    refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [x, subst_length, subst_pairT, subst_chartPoint']
    exact (linear_at _ _ _).eqTrans
      ((outside_affine _ _ (hc.allOpen.wk.impE hi) (hU.allOpen.wk.impE hi)).eqSymm.eqTrans
        (qmul_congr ((center_at _ _ _).eqTrans (qzero_add _ (qnegative_canonical _))).eqSymm
          (outside_at _ _ _).eqSymm))
  have center : Γ ⊢[PRAAx] qprod centerBody (length U) x ≐ linearProduct U (length U) qzero := by
    refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [x, subst_length, subst_pairT, subst_qzero]
    exact (center_at _ _ _).eqTrans (linear_at _ _ _).eqSymm
  exact factored.eqTrans ((product_multiply _ _ _ _).eqTrans (qmul_congr center (.eqRefl _)))

private theorem denominator_center (R N : PTm n) :
    Γ ⊢[PRAAx] denominatorProduct R N qzero ≐ qone := by
  ipra_qfind_at N with (denominatorProduct (Syn.shift R) (var 0) qzero ≐ qone)
    [CountedDiskBlaschkeFactorization.subst_denominatorProduct, subst_qzero, subst_qone]
  · exact GaussianRationalFiniteProduct.product_zero denominatorBody (pairT R qzero)
  · dsimp only [denominatorProduct]
    ipra_gauss_eq with [GaussianRationalFiniteProduct.product_succ denominatorBody (var 0) (pairT (Syn.shift R) qzero),
      denominator_at (Syn.shift R) qzero (var 0), Prf.hyp0] using [denominator, selectedSlope]

/-- When the outside polynomial reads as its lead times the actual
outside root product, the remainder at the radial query is its center
value times the affine product used in the Mercator sum. -/
theorem remainder_normalized (C R U d lead z : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hu : Γ ⊢[PRAAx] canonicalCoefficients U)
    (hz : Γ ⊢[PRAAx] evaluate C (chartPoint z) ≐ qmul lead (linearProduct U (length U) (chartPoint z)))
    (h0 : Γ ⊢[PRAAx] evaluate C qzero ≐ qmul lead (linearProduct U (length U) qzero)) :
    Γ ⊢[PRAAx] evaluate (remainderBuffer C R d (length R)) (chartPoint z) ≐
      qmul (evaluate (remainderBuffer C R d (length R)) qzero) (affineProduct R U z) := by
  have read (v : PTm n) : Γ ⊢[PRAAx] evaluate (remainderBuffer C R d (length R)) v ≐
      qmul (evaluate C v) (denominatorProduct R (length R) v) := by
    have row := denominator_buffer (Γ := Γ) R (length R) v
    exact (GaussianRationalPolynomialProduct.product_evaluation _ _ _ _ _ hc row.andE₁).eqTrans
      (qmul_congr (.eqRefl _) row.andE₂)
  ipra_gauss_eq with [read qzero, read (chartPoint z), h0, denominator_center R (length R), hz,
    outside_linear_product U z hU hu, product_by_root_lists R U z]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorNormalization
