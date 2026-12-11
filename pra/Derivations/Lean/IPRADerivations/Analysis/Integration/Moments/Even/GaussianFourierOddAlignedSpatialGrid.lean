import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddSpatialContinuity

/-! The literal first-moment quadrature on the uniform grid and on
the coarse subgrid sharing its right endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddAlignedSpatialGrid

open_ipra
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianFourierAlignedSpatialGrid (uniformBody uniformData uniform_at subst_uniformData fine_at coarse_at)
open GaussianFourierGridTelescope (subst_gridData)
open GaussianFourierMomentGrid (firstMoment first_at)
open GaussianFourierOddSpatialContinuity (firstObservation)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalHorner (positive_product qmul subst_qmul)
open GaussianRationalRiemannRefinement (leftSum)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstUniformBody (negative : Bool) : PTm 2 :=
  qmul (fraction (var 0) (pairVectorField 6 (var 1) 4)) (inst2 (uniformBody negative) (var 0) (var 1))

theorem first_uniform_at (negative : Bool) (p R k b P c d i : PTm n) : Γ ⊢[PRAAx]
    inst2 (firstUniformBody negative) i (uniformData p R k b P c d) ≐ firstObservation negative p R k b i P c d := by
  let x := uniformData p R k b P c d
  have read : Γ ⊢[PRAAx] fraction i (pairVectorField 6 x 4) ≐ fraction i P := by
    exact fraction_congr _ _ _ _ (.eqRefl i) (pairVectorField_eq (Γ := Γ) 6 ![p,R,k,b,P,c,d] (.eqRefl x) 4)
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (firstUniformBody negative) ≐ _
  simp only [firstUniformBody, subst_qmul, subst_fraction, subst_inst2, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr read (uniform_at negative p R k b P c d i)

theorem fine_first_at (negative : Bool) (p R k b C E N J c d i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] inst2 (GaussianFourierMomentGrid.firstBody negative) i (GaussianFourierGridTelescope.gridData p R k b one C E ((C*J)*N) c d) ≐
      firstObservation negative p R k b (N*J+i) ((E*N)*J) c d := by
  let P := (E*N)*J
  have hP := positive_product (Γ := Γ) (E*N) J (positive_product _ _ hE hN) hJ
  have frac : Γ ⊢[PRAAx] fraction (one*((C*J)*N)+C*i) (E*((C*J)*N)) ≐ fraction (N*J+i) P :=
    (fraction_congr _ (C*(N*J+i)) _ (C*P) (by ipra_ring) (by unfold P; ipra_ring)).eqTrans
      (fraction_cancel C (N*J+i) P hC hP)
  exact (first_at negative i p R k b one C E ((C*J)*N) c d).eqTrans
    (qmul_congr frac (fine_at negative p R k b C E N J c d i hb hC hE hN hJ hd))

theorem coarse_first_at (negative : Bool) (p R k b C E N J c d i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] inst2 (GaussianFourierMomentGrid.firstBody negative) i (GaussianFourierGridTelescope.gridData p R k b one C E N c d) ≐
      firstObservation negative p R k b (N*J+(C*J)*i) ((E*N)*J) c d := by
  have frac : Γ ⊢[PRAAx] fraction (one*N+C*i) (E*N) ≐ fraction (N*J+(C*J)*i) ((E*N)*J) :=
    (fraction_cancel J (one*N+C*i) (E*N) hJ (positive_product _ _ hE hN)).eqSymm.eqTrans
      (fraction_congr _ _ _ _ (by ipra_ring) (by ipra_ring))
  exact (first_at negative i p R k b one C E N c d).eqTrans
    (qmul_congr frac (coarse_at negative p R k b C E N J c d i hb hE hN hJ hd))

/-- Refining the original quadrature by `C*J` gives the uniform mesh
with denominator `E*N*J`, after the omitted left prefix. -/
theorem fine_first_quadrature_suffix (negative : Bool) (p R k b C E N J c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d) :
    let P := (E*N)*J
    Γ ⊢[PRAAx] firstMoment negative p R k b one C E ((C*J)*N) c d ≐
      GaussianRationalRiemannRefinement.leftSum (offB (firstUniformBody negative)) ((C*J)*N)
        (pairT (N*J) (uniformData p R k b P c d)) (C) E := by
  intro P
  unfold firstMoment leftSum
  apply qmul_congr (.eqRefl _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hb, hC, hE, hN, hJ, hd] using [P, Syn.shift, subst_gridData, subst_pairT, subst_uniformData,
    PTm.subst_mul, one]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let M := (sh C*sh J)*sh N
  let P' := (sh E*sh N)*sh J
  let z := uniformData (sh p) (sh R) (sh k) (sh b) P' (sh c) (sh d)
  have right := (offset_at (Γ := lt i M :: Γ.map Fm.shift) (firstUniformBody negative) (sh N*sh J) i z).eqTrans
    (first_uniform_at negative (sh p) (sh R) (sh k) (sh b) P' (sh c) (sh d) (sh N*sh J+i))
  exact (fine_first_at negative (sh p) (sh R) (sh k) (sh b) (sh C) (sh E) (sh N) (sh J) (sh c) (sh d) i
    hb hC hE hN hJ hd).eqTrans right.eqSymm

#print axioms fine_first_quadrature_suffix

end LeanProofs.IPRA.Analysis.GaussianFourierOddAlignedSpatialGrid
