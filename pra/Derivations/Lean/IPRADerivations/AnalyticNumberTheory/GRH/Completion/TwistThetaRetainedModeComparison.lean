import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenCofinalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedKernelFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPoissonAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedSpatialFunding

/-! Transfer the pure Fourier mode estimates to the normalized
residue sum of the actual complex inducing character. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedModeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCompactRiemannName (fraction_congr)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierPhasePoint (point point_negate)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalExponentialTangent (fraction_one)
open GaussianRationalFiniteSum (multiplyBody)
open GaussianRationalHorner (qmul positive_product subst_qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded qnegative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative)
open GeneratedExponentTables (count)
open QSumTactics (qsum_read_mul_left)
open TwistThetaBilateralDualPrefix (bilateralPrefix)
open TwistThetaGaussUnitEnergy (sampleRadius)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare subst_numeratorSquare subst_denominatorSquare)
open TwistThetaRetainedKernelFold (foldBody foldData fold_at subst_foldData even_sum odd_sum)
open TwistThetaRetainedPoissonAssembly (modulation)
open TwistThetaRetainedResidueSum (weightedSum rowDistances pull_factor)
open TwistThetaRetainedSpatialFunding (modelBody modelData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem even_scale (P U V w : PTm n) (hPU : Γ ⊢[PRAAx] le one (P*U)) :
    Γ ⊢[PRAAx] qmul (fraction V (P*U)) w ≐ qmul (modulation qone P U V) w := by
  have read := (fraction_embedding (Γ := Γ) V (P*U) hPU).eqSymm
  exact (qmul_congr read (.eqRefl w)).eqTrans (by ipra_gauss_eq using [modulation])

private theorem odd_scale (P U V w : PTm n)
    (hPU : Γ ⊢[PRAAx] le one (P*U)) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] qmul (qmul (fraction (P*U) V) (TwistThetaOrdinaryResidueComparison.factor P U V)) w ≐
      qmul (modulation (point true one one) P U V) (qnegative w) := by
  let a := fraction (P*U) V
  let b := fraction V (P*U)
  let i := point false (one : PTm n) one
  let v := RationalGaussianEmbedding.embed (GaussianEuclideanDistanceName.fraction V (P*U))
  have inverse := (fraction_product (P*U) V V (P*U) hV hPU).eqTrans
    ((fraction_congr _ _ _ _ (.eqRefl _) (mul_comm V (P*U))).eqTrans
      (fraction_one (P*U*V) (positive_product _ _ hPU hV)))
  have factored : Γ ⊢[PRAAx] qmul (qmul a (TwistThetaOrdinaryResidueComparison.factor P U V)) w ≐
      qmul (qmul a b) (qmul (qmul b i) w) := by
    ipra_gauss_eq using [TwistThetaOrdinaryResidueComparison.factor]
  have orient := point_negate (Γ := Γ) (n := n) one one (le_refl one)
  have read := (fraction_embedding (Γ := Γ) V (P*U) hPU).eqSymm
  refine factored.eqTrans ((qmul_congr inverse (.eqRefl _)).eqTrans ?_)
  have replace : Γ ⊢[PRAAx] qmul qone (qmul (qmul b i) w) ≐ qmul (qmul v i) w := by
    refine (qmul_congr (.eqRefl qone) (qmul_congr (qmul_congr read (.eqRefl i)) (.eqRefl w))).eqTrans ?_
    ipra_gauss_eq
  exact replace.eqTrans (by ipra_gauss_eq with [orient] using [modulation, i, v])

theorem even (a b d c p h K l N U V q z A B : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] lt b (count a))
    (hPU : Γ ⊢[PRAAx] le one ((a*d)*U)) (hB : Γ ⊢[PRAAx] le one B) :
    let P := a*d
    let F := bilateralPrefix a b d c l N V (P*U) zero q z
    (Γ ⊢[PRAAx] TwistThetaEvenCofinalRows.comparisons p (numeratorSquare h P U) (denominatorSquare h V) P K l N U V q z A B) →
    (Γ ⊢[PRAAx] distanceBounded (weightedSum (modelBody false) a b d c (modelData false p h P K U V))
      (qmul (modulation qone P U V) F) (P*(sampleRadius*A)) B) := by
  intro P F modes
  let f := modelBody false
  let g := foldBody false
  let x := modelData false p h P K U V
  let y := foldData P l N U V q z
  let scale := fraction V (P*U)
  have rows : Γ ⊢[PRAAx] rowDistances f (multiplyBody g) P x (pairT scale y) A B := by
    unfold rowDistances
    ipra_enter [hr] with [modes] using
      [P, x, scale, y, TwistThetaRetainedSpatialFunding.subst_modelData, subst_foldData, subst_fraction, subst_pairT,
        TwistThetaEvenCofinalRows.subst_comparisons, subst_numeratorSquare, subst_denominatorSquare]
    ipra_scope r sh Δ shifting [p,h,l,N,U,V,q,z]
    let P' := sh a*sh d
    unfold TwistThetaEvenCofinalRows.comparisons at modes
    ipra_specialize modes at r as row with [hr] using [subst_distanceBounded, subst_qmul, subst_fraction,
      GaussianFourierPeriodization.subst_period, TwistThetaEvenDualKernel.subst_kernel]
    have left := GaussianFourierPeriodization.period_at (Γ := Δ) p' (numeratorSquare h' P' U')
      (denominatorSquare h' V') P' (sh K) r
    have right := qsum_read_mul_left g (fraction V' (P'*U')) r (foldData P' l' N' U' V' q' z')
      (fold_at (Γ := Δ) false P' l' r N' U' V' q' z')
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) row
  have near := TwistThetaRetainedResidueSum.compare f (multiplyBody g) a b d c x (pairT scale y) A B ha hb hB rows
  have read := (pull_factor (Γ := Γ) g a b d c y scale).eqTrans
    ((qmul_congr (.eqRefl scale) (even_sum a b d c l N U V q z)).eqTrans (even_scale P U V F hPU))
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) near

theorem odd (a b d c p h K l N U V q z A B : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] lt b (count a))
    (hPU : Γ ⊢[PRAAx] le one ((a*d)*U)) (hV : Γ ⊢[PRAAx] le one V) (time : Γ ⊢[PRAAx] le U V)
    (hB : Γ ⊢[PRAAx] le one B) :
    let P := a*d
    let F := bilateralPrefix a b d c l N V (P*U) one q z
    (Γ ⊢[PRAAx] TwistThetaOrdinaryResidueComparison.comparisons p (numeratorSquare h P U) (denominatorSquare h V)
      P K l N U V q z A B) →
    (Γ ⊢[PRAAx] distanceBounded (weightedSum (modelBody true) a b d c (modelData true p h P K U V))
      (qmul (modulation (point true one one) P U V) F) (P*(sampleRadius*(P*A))) B) := by
  intro P F modes
  let f := modelBody true
  let g := foldBody true
  let x := modelData true p h P K U V
  let y := foldData P l N U V q z
  let v := fraction (P*U) V
  let factor := TwistThetaOrdinaryResidueComparison.factor P U V
  let scale := qmul v factor
  have rows : Γ ⊢[PRAAx] rowDistances f (multiplyBody g) P x (pairT scale y) (P*A) B := by
    unfold rowDistances
    ipra_enter [hr] with [modes, hV, time, hB] using
      [P, x, scale, v, factor, y, TwistThetaRetainedSpatialFunding.subst_modelData, subst_foldData, subst_fraction,
        subst_qmul, subst_pairT, TwistThetaOrdinaryResidueComparison.subst_factor,
        TwistThetaOrdinaryResidueComparison.subst_comparisons, subst_numeratorSquare, subst_denominatorSquare]
    ipra_scope r sh Δ shifting [p,h,l,N,U,V,q,z]
    let P' := sh a*sh d
    let v' := fraction (P'*U') V'
    let f' := TwistThetaOrdinaryResidueComparison.factor P' U' V'
    let data := GaussianFourierOddPeriodization.data p' (numeratorSquare h' P' U') (denominatorSquare h' V') P' (sh K)
    unfold TwistThetaOrdinaryResidueComparison.comparisons at modes
    ipra_specialize modes at r as row with [hr] using [subst_distanceBounded, subst_qmul,
      TwistThetaOrdinaryResidueComparison.subst_factor, GaussianFourierOddPeriodization.subst_period,
      TwistThetaOrdinaryDualKernel.subst_kernel]
    have cap := fraction_bound (P'*U') V' P' hV (mul_le_mul_left P' time)
    have near := distance_mul_left_one hB cap row
    have left := qsum_read_mul_left GaussianFourierOddPeriodization.periodBody v' r data
      (GaussianFourierOddPeriodization.period_at (Γ := Δ) p' (numeratorSquare h' P' U')
        (denominatorSquare h' V') P' (sh K) r)
    have right := qsum_read_mul_left g (qmul v' f') r (foldData P' l' N' U' V' q' z')
      (fold_at (Γ := Δ) true P' l' r N' U' V' q' z')
    exact distance_congr left.eqSymm ((qmul_associative _ _ _).eqSymm.eqTrans right.eqSymm)
      (.eqRefl _) (.eqRefl _) near
  have near := TwistThetaRetainedResidueSum.compare f (multiplyBody g) a b d c x (pairT scale y) (P*A) B ha hb hB rows
  have read := (pull_factor (Γ := Γ) g a b d c y scale).eqTrans
    ((odd_scale P U V (weightedSum g a b d c y) hPU hV).eqTrans
      (qmul_congr (.eqRefl _) (odd_sum a b d c l N U V q z hPU)))
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) near

#print axioms even
#print axioms odd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedModeComparison
