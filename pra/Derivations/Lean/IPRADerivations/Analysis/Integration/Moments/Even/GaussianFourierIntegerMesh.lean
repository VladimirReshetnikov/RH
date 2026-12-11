import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyCancellation

/-! All retained integer frequency multiples share one spatial Gaussian
quadrature, even when the phase denominator is a rational π clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierIntegerMesh

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianCompactRiemannName (mesh_positive)
open GaussianFourierCofinalTransform (Grid gridWithRatioPanels initialReference cofinal_fourier_transform_ratio)
open GaussianFourierFrequencyCancellation (mass_cancel weight_cancel)
open GaussianFourierFrequencyMesh (subst_mass)
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierGaussianRecurrence (gaussian subst_gaussian)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def enlargedGridWithRatio (adjust : PTm n → PTm n) (B t J e b c d : PTm n) : Grid n :=
  gridWithRatioPanels (fun F => J*adjust F) B t (J*e) b c d

def sharedGridWithRatio (B t J e b c d : PTm n) : Grid n := enlargedGridWithRatio id B t J e b c d

def sharedGrid (t J e b c d : PTm n) : Grid n := sharedGridWithRatio (J*e) t J e b c d

/-- The endpoint can be computed before choosing the frozen rational
frequency and its denominator. -/
theorem height_independent (B t J e b c d : PTm n) :
    (sharedGridWithRatio B t J e b c d).height = (gridWithRatioPanels id B t one one c d).height := rfl

/-- The same spatial panels and observation clock certify every
frequency `j*e/b` with `j ≤ J`, including zero. -/
theorem enlarged_integer_mesh_transform_ratio (adjust : PTm n → PTm n) (B t J j e b c d : PTm n)
    (hGrow : Γ ⊢[PRAAx] le (gridWithRatioPanels id B t (J*e) b c d).frequencyPanels
      (adjust (gridWithRatioPanels id B t (J*e) b c d).frequencyPanels))
    (cap : Γ ⊢[PRAAx] le (J*e) (B*b)) (hJ : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le j J) (he : Γ ⊢[PRAAx] le one e)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := enlargedGridWithRatio adjust B t J e b c d
    Γ ⊢[PRAAx] distanceBounded
      (mass g.clock g.phaseRadius (e*j) b one g.width g.spatialDenominator g.spatialPanels c d)
      (gaussian g.clock (e*j) b c d (initialReference g.cutoff c d)) (num 3) (unit t) := by
  intro g
  let base := (gridWithRatioPanels id B t (J*e) b c d).frequencyPanels
  let F := g.frequencyPanels
  let A := adjust base
  let i := j*A
  let p := g.clock
  let R := g.phaseRadius
  let C := g.width
  let E := g.spatialDenominator
  let N := g.spatialPanels
  let Z := initialReference g.cutoff c d
  let k := e*j
  have heJ := positive_product (Γ := Γ) J e hJ he
  have grow : Γ ⊢[PRAAx] le base F :=
    le_trans hGrow (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A hJ))
  have hi : Γ ⊢[PRAAx] le i F := mul_le_mul_right A hj
  have basePos : Γ ⊢[PRAAx] le one base :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
  have hF : Γ ⊢[PRAAx] le one F := le_trans basePos grow
  have hE : Γ ⊢[PRAAx] le one E := GaussianGammaIntegralCutoffs.eta_den_positive _ _ _
  have hN : Γ ⊢[PRAAx] le one N := positive_product g.refinement
    (GaussianEvenMomentWholeLine.count g.cutoff zero c d) (le_add_right _ _) (mesh_positive _ _ _)
  have h4 : Γ ⊢[PRAAx] le one (num 4*c) := positive_product _ _ (by ipra_le 3) hc
  have coeff : Γ ⊢[PRAAx] (J*e)*i ≐ k*F := by
    change Γ ⊢[PRAAx] (J*e)*(j*A) ≐ (e*j)*(J*A)
    ipra_ring
  have massEq : Γ ⊢[PRAAx] mass p R ((J*e)*i) (b*F) one C E N c d ≐ mass p R (k*F) (b*F) one C E N c d := by
    ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl p, .eqRefl R, coeff, .eqRefl (b*F), .eqRefl one, .eqRefl C, .eqRefl E, .eqRefl N,
        .eqRefl c, .eqRefl d] using [subst_mass]
  have gaussianEq : Γ ⊢[PRAAx] gaussian p ((J*e)*i) (b*F) c d Z ≐ gaussian p (k*F) (b*F) c d Z := by
    ipra_congr (gaussian (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p, coeff, .eqRefl (b*F), .eqRefl c, .eqRefl d, .eqRefl Z] using [subst_gaussian]
  exact distance_congr (massEq.eqTrans (mass_cancel p R k b one C E N c d F hb hE hN hF))
    (gaussianEq.eqTrans (qmul_congr (.eqRefl Z) (weight_cancel p k b d (num 4*c) F hb h4 hF))) (.eqRefl _) (.eqRefl _)
    (cofinal_fourier_transform_ratio (fun W => J*adjust W) B t (J*e) b c d i grow hi cap heJ hb hc hd)

theorem integer_mesh_transform_ratio (B t J j e b c d : PTm n)
    (cap : Γ ⊢[PRAAx] le (J*e) (B*b)) (hJ : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le j J) (he : Γ ⊢[PRAAx] le one e)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := sharedGridWithRatio B t J e b c d
    Γ ⊢[PRAAx] distanceBounded
      (mass g.clock g.phaseRadius (e*j) b one g.width g.spatialDenominator g.spatialPanels c d)
      (gaussian g.clock (e*j) b c d (initialReference g.cutoff c d)) (num 3) (unit t) :=
  enlarged_integer_mesh_transform_ratio id B t J j e b c d (le_refl _) cap hJ hj he hb hc hd

theorem integer_mesh_transform (t J j e b c d : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le j J) (he : Γ ⊢[PRAAx] le one e)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := sharedGrid t J e b c d
    Γ ⊢[PRAAx] distanceBounded
      (mass g.clock g.phaseRadius (e*j) b one g.width g.spatialDenominator g.spatialPanels c d)
      (gaussian g.clock (e*j) b c d (initialReference g.cutoff c d)) (num 3) (unit t) :=
  integer_mesh_transform_ratio (J*e) t J j e b c d
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (J*e) hb)) hJ hj he hb hc hd

#print axioms enlarged_integer_mesh_transform_ratio

#print axioms integer_mesh_transform

end LeanProofs.IPRA.Analysis.GaussianFourierIntegerMesh
