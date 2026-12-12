import IPRADerivations.Analysis.Beta.EulerProducts.GaussianBetaFiniteEulerAtCutoff
import IPRADerivations.Analysis.Beta.Tails.ZeroExtension.GaussianBetaZeroExtendedGrid
import IPRADerivations.Analysis.Beta.Tails.ZeroExtension.GaussianBetaZeroExtensionAligned
import IPRADerivations.Analysis.Integration.CompactGrids.Splits.GaussianCompactAlignedSplit
import IPRADerivations.Analysis.Beta.Partitions.GaussianBetaSharpPartition
import IPRADerivations.Analysis.Beta.Partitions.Alignment.GaussianBetaRefinedFixedCompactComparison
import IPRADerivations.Analysis.Euler.CompactExhaustion.Names.GaussianEulerImproperName
import IPRADerivations.Analysis.Gamma.Integrals.CompactQuadrature.GaussianGammaCompactCutoffGeometry

/-!
# Binding the shared grid to the original finite and improper Euler names

The extended beta quadrature loses only the aligned-time sampling error
when its zero exterior is removed. The Euler quadrature uses a mesh
refining the literal improper sampler at the same cutoff.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBetaSharpFiniteBinding

open_ipra
open GaussianBetaFiniteEulerComparison (supportWidth support_width_endpoint)
open GaussianBetaSharpPartition (exteriorWidth)
open GaussianBetaKernelGridComparison (sampleDataBeta)
open GaussianGammaCompactQuadratureBoundary (width width_bound exact_right_endpoint)
open GaussianGammaIntegralCutoffs (etaDen eta_den_positive top)
open GaussianGammaEulerCompactQuadrature (conservativeCells)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (quadrature)
open GaussianCompactAlignedSplit (quadrature_congr quadrature_empty quadrature_canonical)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianGammaEulerReciprocalInverse (eulerF eulerData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fullBeta (p k A R K z B N : PTm n) : PTm n :=
  GaussianBetaZeroExtendedGrid.sample p (width k A R*K) one (width k A R) (etaDen k A R) z B N
def fullEuler (p k A R K z B : PTm n) : PTm n :=
  quadrature GaussianEulerIntegrandName.evaluatorF p (width k A R*K) one (width k A R)
    (etaDen k A R) (GaussianEulerIntegrandName.fixedData z B)
def multiplier (H k A R : PTm n) : PTm n := H*conservativeCells (k+num 4) k A R

theorem multiplier_positive (H k A R : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one (multiplier H k A R) :=
  GaussianBetaRefinedFixedCompactComparison.refined_mesh_positive (k+num 4) H k A R hH

theorem support_and_exterior_width (k A R N : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hTop : Γ ⊢[PRAAx] le N (top k A R)) :
    Γ ⊢[PRAAx] supportWidth (etaDen k A R) N+exteriorWidth k A R N ≐ width k A R :=
  add_left_cancel (a := one) ((show Γ ⊢[PRAAx] one+(supportWidth (etaDen k A R) N+exteriorWidth k A R N) ≐
      (one+supportWidth (etaDen k A R) N)+exteriorWidth k A R N by ipra_ring).eqTrans
    ((congrAdd (support_width_endpoint (etaDen k A R) N (eta_den_positive k A R) hN) (.eqRefl _)).eqTrans
      ((eq_add_of_le (mul_le_mul_left (etaDen k A R) hTop)).eqSymm.eqTrans (exact_right_endpoint k A R).eqSymm)))

private theorem exterior_at_shared_count (p a C E K z B N : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hK : Γ ⊢[PRAAx] le one K) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le (E*N) a) :
    Γ ⊢[PRAAx] GaussianBetaZeroExtendedGrid.sample p (C*K) a C E z B N ≐ qzero :=
  Prf.orE (zero_or_succ C)
    ((quadrature_congr GaussianBetaZeroExtension.evaluatorF (.eqRefl p) ((congrMul Prf.hyp0 (.eqRefl K)).eqTrans (zero_mul K))
      (.eqRefl a) (.eqRefl C) (.eqRefl E) (.eqRefl (sampleDataBeta z B N))).eqTrans
      (quadrature_empty GaussianBetaZeroExtension.evaluatorF p a C E (sampleDataBeta z B N)))
    (GaussianBetaZeroExtendedGrid.exterior_grid_zero p (C*K) a C E z B N
      hE.wk (positive_product _ _ (Order.zero_lt_of_eq_succ Prf.hyp0) hK.wk) hN.wk ha.wk)

/-- The full extended grid and the original finite-support grid differ by
the aligned-time error alone. -/
theorem finite_support_comparison (p k A R K z B N : PTm n)
    (h : Γ ⊢[PRAAx] GaussianGammaEulerCompactQuadrature.source z R B)
    (hN : Γ ⊢[PRAAx] le one N) (hTop : Γ ⊢[PRAAx] le N (top k A R))
    (hK : Γ ⊢[PRAAx] le one K) : Γ ⊢[PRAAx]
    distanceBounded (fullBeta p k A R K z B N)
      (GaussianBetaFiniteEulerAtCutoff.observation p k z R B A N (supportWidth (etaDen k A R) N*K))
      (two*width k A R) (etaDen k A R*unit p) := by
  let F := GaussianBetaZeroExtension.evaluatorF
  let E := etaDen k A R
  let U := supportWidth E N
  let X := exteriorWidth k A R N
  let x := sampleDataBeta z B N
  have hE := eta_den_positive (Γ := Γ) k A R
  have hs := support_width_endpoint E N hE hN
  have hw := support_and_exterior_width k A R N hN hTop
  exact distance_congr (quadrature_congr F (.eqRefl p) (congrMul hw (.eqRefl K)) (.eqRefl one) hw (.eqRefl E) (.eqRefl x))
    (((qadd_congr (.eqRefl (quadrature F p (U*K) one U E x))
        (exterior_at_shared_count p (one+U) X E K z B N hE hK hN (le_congr (.eqRefl _) hs.eqSymm (le_refl _)))).eqTrans
      (GaussianRationalLinearProduct.qadd_zero_right _ (quadrature_canonical F p (U*K) one U E x))).eqTrans
      (GaussianBetaZeroExtendedGrid.same_supported_grid p (U*K) one U E z B N (le_congr hs.eqSymm (.eqRefl _) (le_refl _))))
    (congrMul (.eqRefl two) hw) (.eqRefl _)
    (GaussianCompactAlignedSplit.shared_step_additivity F p one U X E K x
      (.andI (le_refl one) (.andI hE (.andI hK
        (GaussianBetaZeroExtensionAligned.original_aligned_samples z R B E N (U+X) (.andI h.andE₁ (.andI hE h.andE₂)) hN)))))

/-- The shared extended-grid observation approximates the original finite
Euler name at an independent query. -/
theorem original_finite_euler (t p q k z R B A N K : PTm n)
    (h : Γ ⊢[PRAAx] GaussianBetaFiniteEulerComparison.source z R B A N)
    (hTop : Γ ⊢[PRAAx] le N (top k A R)) (hK : Γ ⊢[PRAAx] le one K)
    (hk : Γ ⊢[PRAAx] le (GaussianBetaFiniteEulerAtCutoff.minimumCutoff t A) k)
    (hM : Γ ⊢[PRAAx] le (GaussianBetaFiniteEulerAtCutoff.minimumCells t k z R B A N)
      (supportWidth (etaDen k A R) N*K))
    (hp : Γ ⊢[PRAAx] le (GaussianBetaFiniteEulerAtCutoff.minimumPrecision t k z R B A N
      (supportWidth (etaDen k A R) N*K)) p)
    (hTime : Γ ⊢[PRAAx] le (two*top k A R*unit t) (unit p)) : Γ ⊢[PRAAx]
      distanceBounded (fullBeta p k A R K z B N) (ap2 eulerF q (eulerData z R B A N))
        (unit t+two*unit q) (unit t*unit q) := by
  let E := etaDen k A R
  let W := width k A R
  let U := unit t
  have hu := unit_positive (Γ := Γ) t
  have hd := positive_product _ _ hu (unit_positive q)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hu hd) hd (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hu hd
      (distance_radius_mono _ _ _ _ one U (positive_product E _ (eta_den_positive k A R) (unit_positive p)) hu
        (le_trans (le_congr (by ipra_ring) (show Γ ⊢[PRAAx] (E*top k A R)*two*U ≐ (two*top k A R*U)*E by ipra_ring)
          (mul_le_mul_right U (mul_le_mul_right two (width_bound k A R))))
          (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right E hTime)))
        (finite_support_comparison p k A R K z B N h.andE₁.andE₂.andE₁
          (GaussianBetaFiniteEulerComparison.degree_positive z R B A N h) hTop hK))
      (GaussianBetaFiniteEulerAtCutoff.original_at_cutoff t p q k z R B A N (supportWidth E N*K) h hk hM hp))

/-- The common multiplier refines the compact grid used by the actual
improper sampler. An independent output query costs its own observation error. -/
theorem original_improper_euler (t p v k z R B A H : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerImproperName.source z R B A)
    (hH : Γ ⊢[PRAAx] le one H) (ht : Γ ⊢[PRAAx] le t k)
    (hp : Γ ⊢[PRAAx] le (GaussianBetaRefinedFixedCompactComparison.referencePrecision (k+num 4) k A R) p) :
    Γ ⊢[PRAAx] distanceBounded (fullEuler p k A R (multiplier H k A R) z B)
      (ap2 GaussianEulerImproperName.nameF v (GaussianEulerImproperName.data z R B A))
      (unit t+num 4*unit v) (unit t*unit v) := by
  let W := width k A R
  let q := k+num 4
  let U := unit t
  let V := unit v
  have hu := unit_positive (Γ := Γ) t
  have hv := unit_positive (Γ := Γ) v
  have hd := positive_product _ _ hu hv
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hu hd) hd (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hu hd
      (distance_radius_mono _ _ _ _ (num 3) U (unit_positive (q+num 6)) hu
        (mul_le_mul_right (num 3) (GaussianExponentialReference.unit_monotone
          (le_trans ht (le_trans (le_add_right _ _) (le_add_right _ _)))) |> le_congr (mul_comm _ _) (mul_comm _ _))
        (distance_congr
          (quadrature_congr GaussianEulerIntegrandName.evaluatorF (.eqRefl p)
            (by ipra_ring : Γ ⊢[PRAAx] W*(H*conservativeCells q k A R) ≐ (W*H)*conservativeCells q k A R)
            (.eqRefl one) (.eqRefl W) (.eqRefl (etaDen k A R)) (.eqRefl (GaussianEulerIntegrandName.fixedData z B))).eqSymm
          (GaussianEulerImproperName.original_observation k z R B A).eqSymm (.eqRefl _) (.eqRefl _)
          (GaussianBetaRefinedFixedCompactComparison.original_euler_refinement p q (W*H) z R B k A h.andE₁
            (positive_product W H (GaussianGammaCompactCutoffGeometry.width_positive k A R) hH) hp)))
      (distance_radius_mono _ _ _ _ (U+V) (U*V) (positive_product _ _ (unit_positive k) hv) hd
        (le_congr (by ipra_ring) (by ipra_ring)
          (add_le_add_right (unit k*U*V) (mul_le_mul_right (V*V) (GaussianExponentialReference.unit_monotone ht))))
        (GaussianEulerImproperName.observations k v z R B A h)))

theorem actual_extended_grid_original_finite_Euler_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
      ((GaussianBetaFiniteEulerComparison.source (var 4) (var 5) (var 6) (var 7) (var 8) ⋏
        le (var 8) (top (var 3) (var 7) (var 5)) ⋏ le one (var 9) ⋏
        le (GaussianBetaFiniteEulerAtCutoff.minimumCutoff (var 0) (var 7)) (var 3) ⋏
        le (GaussianBetaFiniteEulerAtCutoff.minimumCells (var 0) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
          (supportWidth (etaDen (var 3) (var 7) (var 5)) (var 8)*var 9) ⋏
        le (GaussianBetaFiniteEulerAtCutoff.minimumPrecision (var 0) (var 3) (var 4) (var 5) (var 6)
          (var 7) (var 8) (supportWidth (etaDen (var 3) (var 7) (var 5)) (var 8)*var 9)) (var 1) ⋏
        le (two*top (var 3) (var 7) (var 5)*unit (var 0)) (unit (var 1))) ⟶
        distanceBounded (fullBeta (var 1) (var 3) (var 7) (var 5) (var 9) (var 4) (var 6) (var 8))
          (ap2 eulerF (var 2) (eulerData (var 4) (var 5) (var 6) (var 7) (var 8)))
          (unit (var 0)+two*unit (var 2)) (unit (var 0)*unit (var 2))) :=
  closeUniv 10 (.impI (original_finite_euler _ _ _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

theorem actual_shared_grid_original_improper_Euler_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
      ((GaussianEulerImproperName.source (var 4) (var 5) (var 6) (var 7) ⋏
        le one (var 8) ⋏ le (var 0) (var 3) ⋏
        le (GaussianBetaRefinedFixedCompactComparison.referencePrecision (var 3+num 4) (var 3) (var 7) (var 5)) (var 1)) ⟶
        distanceBounded (fullEuler (var 1) (var 3) (var 7) (var 5)
          (multiplier (var 8) (var 3) (var 7) (var 5)) (var 4) (var 6))
          (ap2 GaussianEulerImproperName.nameF (var 2) (GaussianEulerImproperName.data (var 4) (var 5) (var 6) (var 7)))
          (unit (var 0)+num 4*unit (var 2)) (unit (var 0)*unit (var 2))) :=
  closeUniv 9 (.impI (original_improper_euler _ _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.Analysis.GaussianBetaSharpFiniteBinding
