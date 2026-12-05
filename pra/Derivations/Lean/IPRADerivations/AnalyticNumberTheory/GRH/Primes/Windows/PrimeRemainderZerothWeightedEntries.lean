import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothActiveRow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNormalizedGeometricEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderObservationSchedule
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference

/-! Sum the exact original integer-hinge errors on their original
arithmetic coefficient mass and cancel the common factorials. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothWeightedEntries

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (positive_product qmul subst_qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalRoundedPower (distance_mul_left multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open PrimeRemainderEntryFold (prime_fold_distance weightedBody)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData logNum)
open PrimeRemainderNormalizedGeometricEntries (normalizedEntry)
open PrimeRemainderObservedEntryFold (Observation geometricBody negativeBody)
open PrimeRemainderZerothActiveRow
  (clipped_hinge_against_entries combinedEntryAt combinedEntryBody combined_entry_body_at)
open PrimeRemainderZerothPrimeMass (clippedBody clipped_body_at normalizedPrimeMass normalized_prime_mass_readback)
open PrimeRemainderZerothRateFactor (negativeGap negativeMassFactor)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

def coefficient (data : Observation) (x : PTm n) : PTm n :=
  negativeMassFactor (scalarAt data.grid.denominator x) (pw (scalarAt data.grid.scale x) (num 3))

ipra_subst coefficient [negativeMassFactor,negativeGap,subst_scalarAt,GaussianDominantPairAlgebra.subst_radiusPoint,
  PTm.subst_monus,PTm.subst_succ,subst_ap2,PTm.subst_num]

private theorem weighted_at (w f : PTm 2) (i x : PTm n) :
    inst2 (weightedBody w f) i x = qmul (naturalPoint (inst2 w i x)) (inst2 f i x) := by
  simp only [weightedBody,inst2,subst_qmul,subst_naturalPoint]

private theorem move_factor (c m y : PTm n) :
    Γ ⊢[PRAAx] qmul m (qmul c y) ≐ qmul c (qmul m y) :=
  (qmul_associative m c y).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative m c) (.eqRefl _)).eqTrans (qmul_associative c m y))

private theorem signed_entry_sum (data : Observation) (w : PTm 2) (N x : PTm n) :
    let C := coefficient data x
    let P := sum (weightedBody w (geometricBody data)) N x
    let Q := sum (weightedBody w (negativeBody data)) N x
    Γ ⊢[PRAAx] sum (weightedBody w (combinedEntryBody data)) N x ≐ qsub P (qmul C Q) := by
  intro C P Q
  let f := weightedBody w (geometricBody data)
  let g := weightedBody w (negativeBody data)
  let G := multiplyBody g
  let B := differenceBody f G
  have eq : Γ ⊢[PRAAx] sum (weightedBody w (combinedEntryBody data)) N x ≐ sum B N (pairT x (pairT C x)) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    let c := coefficient data X
    let a := naturalPoint (inst2 w i X)
    let u := inst2 (geometricBody data) i X
    let v := inst2 (negativeBody data) i X
    have sumRead := (difference_body_at (Γ := Δ) f G i X (pairT c X)).eqTrans
      (qsub_congr (.eqRefl _) (multiply_body_at g c i X))
    have row : Δ ⊢[PRAAx] inst2 (weightedBody w (combinedEntryBody data)) i X ≐
        inst2 B i (pairT X (pairT c X)) := by
      rw [weighted_at,combined_entry_body_at]
      exact ((multiplication_difference a u (qmul c v)).eqSymm.eqTrans
        (qsub_congr (.eqRefl _) (move_factor c a v))).eqTrans
        (by simpa only [a,u,v,f,g,weighted_at] using sumRead.eqSymm)
    simpa only [Δ,i,X,Syn.shift,subst_pairT,C,c,subst_coefficient] using row
  exact eq.eqTrans ((finite_sum_difference f G N x (pairT C x)).eqTrans
    (qsub_congr (.eqRefl P) (sum_multiply g C N x)))

/-- The original normalized prime moment lies within the paid original
harmonic coefficient mass of the two normalized zeroth entry folds. -/
theorem normalized_prime_mass_against_entries (data : Observation) (smoothing : SmoothingData) (r x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*r) (scalarAt data.length x))
    (hOrder : Γ ⊢[PRAAx] scalarAt data.grid.order x ≐ zero)
    (hSampleOrder : Γ ⊢[PRAAx] scalarAt data.order x ≐ zero)
    (hN : Γ ⊢[PRAAx] le one (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x)) :
    let B := binaryLength (scalarAt smoothing.cutoff x)
    Γ ⊢[PRAAx] distanceBounded (normalizedPrimeMass data.grid data.length smoothing x)
      (qsub (normalizedEntry false data smoothing x)
        (qmul (coefficient data x) (normalizedEntry true data smoothing x))) (num 4*(B+num 4)) (unit r) := by
  intro B
  let N := scalarAt smoothing.cutoff x
  let M := scalarAt smoothing.mesh x
  let F := fact (scalarAt smoothing.horizon x)
  let D := fact N*F
  let U := unit r
  let C := coefficient data x
  let w := arithmeticCoefficient smoothing
  let f := clippedBody data.grid data.length
  let g := combinedEntryBody data
  let A := radiusPoint one D
  let P := sum (weightedBody w (geometricBody data)) (succ N) x
  let Q := sum (weightedBody w (negativeBody data)) (succ N) x
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (GammaEulerMesh.factorial_positive _) (GammaEulerMesh.factorial_positive _)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have rows : Γ ⊢[PRAAx] termsDistance f g (succ N) x x two U := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh (succ N)) :: Γ.map Fm.shift
    have small : Δ ⊢[PRAAx] le one (scalarAt data.grid.denominator (sh x)) := by
      simpa only [Δ,sh,Syn.shift,subst_scalarAt] using (Order.shift_one_le hS).wk
    have horizon : Δ ⊢[PRAAx] le (scalarAt data.grid.denominator (sh x)*sh r) (scalarAt data.length (sh x)) := by
      simpa only [Δ,sh,Syn.shift,subst_scalarAt,PTm.subst_mul] using (Order.shift_le hH).wk
    have order : Δ ⊢[PRAAx] scalarAt data.grid.order (sh x) ≐ zero := by
      simpa only [Δ,sh,Syn.shift,subst_scalarAt,PTm.subst_zero] using (Order.shift_eq hOrder).wk
    have observation : Δ ⊢[PRAAx] scalarAt data.order (sh x) ≐ zero := by
      simpa only [Δ,sh,Syn.shift,subst_scalarAt,PTm.subst_zero] using (Order.shift_eq hSampleOrder).wk
    simpa only [Δ,i,sh,Syn.shift,U,subst_unit,two,one,PTm.subst_succ,PTm.subst_zero,f,g,
      clipped_body_at,combined_entry_body_at] using
      (clipped_hinge_against_entries data (sh r) i (sh x) small horizon order observation)
  have original := prime_fold_distance smoothing f g x two U hN hM hL hCheb hU rows
  have scale := distance_mul_left hD hU (radius_bounded one D hD) original
  have log : Γ ⊢[PRAAx] le (logNum M F N) (B*F) :=
    Order.monus_le_of_le_add (le_trans
      (HarmonicChebyshev.S_mono F (mul_le_mul_left M (binary_length_correct N).andE₁))
      (HarmonicLogPow2.S_pow2 M F B))
  have mass : Γ ⊢[PRAAx] le (one*(two*(two*fact N*(logNum M F N+num 4*F)))) ((num 4*(B+num 4))*D) :=
    le_congr (by ipra_ring) (by dsimp only [D]; ipra_ring)
      (mul_le_mul_left (num 4*fact N) (add_le_add_right (num 4*F) log))
  have paid := distance_radius_mono _ _ _ _ (num 4*(B+num 4)) U
    (positive_product _ _ hD hU) hU
    (le_congr (.eqRefl _) (mul_assoc _ _ _) (mul_le_mul_right U mass)) scale
  have read : Γ ⊢[PRAAx] qmul A (sum (weightedBody w g) (succ N) x) ≐
      qsub (normalizedEntry false data smoothing x) (qmul C (normalizedEntry true data smoothing x)) :=
    (qmul_congr (.eqRefl A) (signed_entry_sum data w (succ N) x)).eqTrans
      ((multiplication_difference A P (qmul C Q)).eqSymm.eqTrans (qsub_congr (.eqRefl _) (move_factor C A Q)))
  exact distance_congr (normalized_prime_mass_readback data.grid data.length smoothing x).eqSymm
    read (.eqRefl _) (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothWeightedEntries
