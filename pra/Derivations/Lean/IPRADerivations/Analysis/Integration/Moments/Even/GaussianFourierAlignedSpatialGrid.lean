import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyCancellation

/-! An integer-endpoint spatial quadrature is an exact suffix of a
uniform grid when the spatial resolution is a suitable multiple. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierAlignedSpatialGrid

open_ipra
open ComplexLogarithmRemainder (scale oneCode)
open GaussianFourierFrequencyCancellation (point_cancel weight_cancel)
open GaussianFourierGridTelescope (gridBody gridData subst_gridData grid_at)
open GaussianFourierMomentCommonGrid (subst_weight)
open GaussianFourierMomentGrid (zeroMoment)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierProductCell (observation)
open GaussianGammaCanonicalExponent (constantF)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (canonical_unique positive_product ofGaussian_canonical ofGaussian_represents represents_congr)
open GaussianRationalRiemannRefinement (leftSum weight)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr rescale_to)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact cancellation of a common spatial numerator and denominator
factor, including both the Gaussian weight and its Fourier phase. -/
theorem observation_spatial_cancel (negative : Bool) (p R k b A B c d F : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one d) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] observation negative p R k b (A*F) (B*F) c d ≐ observation negative p R k b A B c d := by
  have equalArg : Γ ⊢[PRAAx] GaussianFourierPhasePoint.point negative (k*(A*F)) (b*(B*F)) ≐
      GaussianFourierPhasePoint.point negative ((k*A)*F) ((b*B)*F) := by
    ipra_congr (GaussianFourierPhasePoint.point negative (var 0) (var 1) : PTm 2) with [by ipra_ring, by ipra_ring]
  have read := equalArg.eqTrans (point_cancel negative (k*A) (b*B) F (positive_product _ _ hb hB) hF)
  have eqPhase : Γ ⊢[PRAAx] phase negative p R (k*(A*F)) (b*(B*F)) ≐ phase negative p R (k*A) (b*B) := by
    ipra_congr (GaussianRadiusExponentialName.sample constantF (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl R, .eqRefl p, read] using [phase]
  exact qmul_congr (weight_cancel p A B c d F hB hd hF) eqPhase

theorem observation_congr (negative : Bool) (p R k b c d : PTm n) {a a' B B' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] observation negative p R k b a B c d ≐ observation negative p R k b a' B' c d := by
  ipra_congr (observation negative (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl p, .eqRefl R, .eqRefl k, .eqRefl b, ha, hB, .eqRefl c, .eqRefl d] using [observation, phase, subst_weight]

private def uniformTerm (negative : Bool) : PTm 8 :=
  observation negative (var 1) (var 2) (var 3) (var 4) (var 0) (var 5) (var 6) (var 7)

def uniformBody (negative : Bool) : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 6 (var 1))) (uniformTerm negative)

def uniformData (p R k b P c d : PTm n) : PTm n := pairVector 6 ![p,R,k,b,P,c,d]
ipra_subst uniformData [pairVector, subst_pairT]

theorem uniform_at (negative : Bool) (p R k b P c d i : PTm n) : Γ ⊢[PRAAx]
    inst2 (uniformBody negative) i (uniformData p R k b P c d) ≐ observation negative p R k b i P c d := by
  simpa [inst2, uniformBody, uniformTerm, uniformData, observation, phase, subst_weight] using
    subst_pairVector_eq (Γ := Γ) (uniformTerm negative) i ![p,R,k,b,P,c,d]

/-- The refined node is exactly one point in the uniform grid. -/
theorem fine_at (negative : Bool) (p R k b C E N J c d i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] inst2 (gridBody false negative) i (gridData p R k b one C E ((C*J)*N) c d) ≐
      observation negative p R k b (N*J+i) ((E*N)*J) c d := by
  have hP := positive_product (Γ := Γ) (E*N) J (positive_product _ _ hE hN) hJ
  exact (grid_at false negative i p R k b one C E ((C*J)*N) c d).eqTrans
    ((observation_congr negative p R k b c d (by ipra_ring) (by ipra_ring)).eqTrans
      (observation_spatial_cancel negative p R k b (N*J+i) ((E*N)*J) c d C hb hP hd hC))

/-- The coarse left endpoint is read at the same uniform spatial
denominator as all its refined subcells. -/
theorem coarse_at (negative : Bool) (p R k b C E N J c d i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] inst2 (gridBody false negative) i (gridData p R k b one C E N c d) ≐
      observation negative p R k b (N*J+(C*J)*i) ((E*N)*J) c d :=
  (grid_at false negative i p R k b one C E N c d).eqTrans
    ((observation_spatial_cancel negative p R k b (one*N+C*i) (E*N) c d J hb (positive_product _ _ hE hN) hd hJ).eqSymm.eqTrans
      (observation_congr negative p R k b c d (by ipra_ring) (.eqRefl _)))

private theorem refine_weight (C E N J : PTm n) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] weight C E ((C*J)*N) ≐ weight one one ((E*N)*J) := by
  let P := (E*N)*J
  let D := E*((C*J)*N)
  have hP := positive_product (Γ := Γ) (E*N) J (positive_product _ _ hE hN) hJ
  have hD := positive_product (Γ := Γ) E ((C*J)*N) hE (positive_product _ _ (positive_product _ _ hC hJ) hN)
  have target := rescale_to (weight one one P) (scale one oneCode) (one*P) C D
    (ofGaussian_represents _ _ (positive_product _ _ (le_refl one) hP)) (by unfold D P; ipra_ring)
  apply canonical_unique _ _ (scale C (scale one oneCode)) D (ofGaussian_canonical _ _ hD)
    (ofGaussian_canonical _ _ (positive_product _ _ (le_refl one) hP)) hD ?_ target
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) (ofGaussian_represents _ _ hD)
  apply GaussianRootAlgebra.equal_of_values <;>
    simp only [GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale] <;> ipra_simps <;> ring

/-- Refining the original quadrature by `C*J` gives the uniform mesh
with denominator `E*N*J`, after the omitted left prefix. -/
theorem fine_quadrature_suffix (negative : Bool) (p R k b C E N J c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d) :
    let P := (E*N)*J
    Γ ⊢[PRAAx] zeroMoment negative p R k b one C E ((C*J)*N) c d ≐
      GaussianRationalRiemannRefinement.leftSum (offB (uniformBody negative)) ((C*J)*N)
        (pairT (N*J) (uniformData p R k b P c d)) (C) E := by
  intro P
  unfold zeroMoment leftSum
  apply qmul_congr (.eqRefl _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hb, hC, hE, hN, hJ, hd] using [P, Syn.shift, subst_gridData, subst_pairT, subst_uniformData,
    PTm.subst_mul, one]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let M := (sh C*sh J)*sh N
  let P' := (sh E*sh N)*sh J
  let z := uniformData (sh p) (sh R) (sh k) (sh b) P' (sh c) (sh d)
  have right := (offset_at (Γ := lt i M :: Γ.map Fm.shift) (uniformBody negative) (sh N*sh J) i z).eqTrans
    (uniform_at negative (sh p) (sh R) (sh k) (sh b) P' (sh c) (sh d) (sh N*sh J+i))
  exact (fine_at negative (sh p) (sh R) (sh k) (sh b) (sh C) (sh E) (sh N) (sh J) (sh c) (sh d) i
    hb hC hE hN hJ hd).eqTrans right.eqSymm

theorem fine_mesh_weight (C E N J : PTm n) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] weight C E ((C*J)*N) ≐ weight one one ((E*N)*J) :=
  refine_weight C E N J hC hE hN hJ

#print axioms fine_quadrature_suffix
#print axioms fine_mesh_weight

end LeanProofs.IPRA.Analysis.GaussianFourierAlignedSpatialGrid
