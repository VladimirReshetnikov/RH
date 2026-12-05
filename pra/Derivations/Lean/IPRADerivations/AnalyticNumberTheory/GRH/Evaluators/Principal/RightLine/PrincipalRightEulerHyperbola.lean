import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightEulerCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianDirichletHyperbola

/-! Principal prime-power and Dirichlet rows on the same finite arithmetic hyperbola. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightEulerHyperbola

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (projections projections_pack)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_associative)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open PrincipalRightEulerCutoff (cutoffConvolution cutoffDerivative data subst_data convolutionBody convolution_body_at
  rowBudget summed_at_cutoff_clock)
open PrincipalRightPrimePowerConvolution (convolutionRow dirichletRow subst_dirichletRow)
open RetainedEulerCutoffClock (cutoffClock)
open RetainedEulerWeightedProduct (logWeight subst_logWeight)
open RetainedGaussianDirichletHyperbola (cell cellBody cell_body_at factorBody
  positive_divisor_row_of_zero_first divisor_convolution_as_hyperbola)
open RetainedPrimePowerConvolution (divisorBit divisor_log_zero)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def field (i : Fin 7) (x : PTm n) : PTm n := at1 (projections 7 i) x

private theorem subst_field {r : ℕ} (i : Fin 7) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

def dirichletBody : PTm 2 :=
  let x := var 1
  dirichletRow (field 0 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) (var 0)

theorem dirichlet_body_at (q l K p tpos tneg den m : PTm n) :
    Γ ⊢[PRAAx] inst2 dirichletBody m (data q l K p tpos tneg den) ≐
      dirichletRow q K p tpos tneg den m := by
  let xs : Fin 7 → PTm n := ![q,l,K,p,tpos,tneg,den]
  let x := data q l K p tpos tneg den
  have get (j : Fin 7) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [dirichletBody,inst2,subst_dirichletRow,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have e : Γ ⊢[PRAAx] dirichletRow (field 0 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) m ≐
      dirichletRow (xs 0) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) m := by
    ipra_congr (dirichletRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [get 0,get 2,get 3,get 4,get 5,get 6,.eqRefl _]
  simpa [xs] using e

/-- The prime-power indicator and the original logarithm weight multiply the literal principal row. -/
def eulerBody : PTm 2 := qmul (logWeight (field 1 (var 1)) (var 0)) dirichletBody

theorem euler_body_at (q l K p tpos tneg den m : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerBody m (data q l K p tpos tneg den) ≐
      qmul (logWeight l m) (dirichletRow q K p tpos tneg den m) := by
  let x := data q l K p tpos tneg den
  let xs : Fin 7 → PTm n := ![q,l,K,p,tpos,tneg,den]
  have hl : Γ ⊢[PRAAx] field 1 x ≐ l := projections_pack xs 1
  have read : Γ ⊢[PRAAx] logWeight (field 1 x) m ≐ logWeight l m := by
    ipra_congr (logWeight (var 0) (var 1) : PTm 2) with [hl,.eqRefl m] using [subst_logWeight]
  simp only [eulerBody,inst2,GaussianRationalHorner.subst_qmul,subst_logWeight,subst_field,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr read (dirichlet_body_at q l K p tpos tneg den m)

private abbrev matrixBody : PTm 3 := cellBody eulerBody dirichletBody

private theorem cell_as_convolution_row (q l K p tpos tneg den i j : PTm n) :
    Γ ⊢[PRAAx] inst3 matrixBody i j (data q l K p tpos tneg den) ≐
      convolutionRow q l K p tpos tneg den (succ i) (succ j) := by
  let m := succ i
  let d := succ j
  let x := data q l K p tpos tneg den
  let L := logWeight l d
  let A := dirichletRow q K p tpos tneg den d
  let B := dirichletRow q K p tpos tneg den (quo m d)
  let M := naturalPoint (divisorBit m d)
  have posBit : Γ ⊢[PRAAx] divisorBit m d ≐ eqb (rem m d) zero :=
    (congrMul (sg_succ j) (.eqRefl _)).eqTrans (one_mul _)
  have mask : Γ ⊢[PRAAx] radiusPoint (eqb (rem m d) zero) one ≐ M :=
    radius_congr posBit.eqSymm (.eqRefl one)
  have value : Γ ⊢[PRAAx] cell eulerBody dirichletBody m d x ≐ qmul M (qmul (qmul L A) B) :=
    qmul_congr mask (qmul_congr (euler_body_at q l K p tpos tneg den d)
      (dirichlet_body_at q l K p tpos tneg den (quo m d)))
  have grouped : Γ ⊢[PRAAx] qmul M (qmul (qmul L A) B) ≐ convolutionRow q l K p tpos tneg den m d :=
    (qmul_congr (.eqRefl M) (qmul_associative L A B)).eqTrans
      (qmul_associative M L (qmul A B)).eqSymm
  rw [cell_body_at]
  exact value.eqTrans grouped

private theorem conv_zero_bit (q l K p tpos tneg den m d : PTm n)
    (h : Γ ⊢[PRAAx] divisorBit m d ≐ zero) :
    Γ ⊢[PRAAx] convolutionRow q l K p tpos tneg den m d ≐ qzero :=
  (qmul_congr (divisor_log_zero l m d h) (.eqRefl _)).eqTrans (qmul_zero_left _)

def cutoffProduct (q l K p tpos tneg den X : PTm n) : PTm n :=
  sum (factorBody eulerBody dirichletBody) X (pairT X (data q l K p tpos tneg den))

theorem convolution_as_hyperbolic_product (q l K p tpos tneg den X : PTm n) :
    Γ ⊢[PRAAx] cutoffConvolution q l K p tpos tneg den X ≐ cutoffProduct q l K p tpos tneg den X := by
  let x := data q l K p tpos tneg den
  refine divisor_convolution_as_hyperbola eulerBody dirichletBody convolutionBody X x (.allI (.impI ?_))
  simp only [x,Syn.shift,subst_data]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  let y := PrincipalRightPrimePowerConvolution.data (sh q) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) (succ i)
  have firstEq := (PrincipalRightPrimePowerConvolution.body_at (Γ := Δ)
    (sh q) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) (succ i) zero).eqTrans
      (conv_zero_bit (sh q) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) (succ i) zero
        (mul_eq_zero_of_left sg_zero))
  have hrow : Δ ⊢[PRAAx] GaussianRationalFubini.row matrixBody i (succ i)
      (data (sh q) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den)) ≐
      sum PrincipalRightPrimePowerConvolution.body (succ (succ i)) y := by
    refine (positive_divisor_row_of_zero_first eulerBody dirichletBody PrincipalRightPrimePowerConvolution.body i
      (data (sh q) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den)) y firstEq ?_).eqSymm
    refine .allI (.impI ?_)
    simp only [y,Syn.shift,PrincipalRightPrimePowerConvolution.subst_data,subst_data,ConciseIPRA.PTm.subst_succ]
    let sh₂ (u : PTm (n+1)) := Syn.shift u
    let j : PTm (n+2) := var 0
    let Δ₂ := lt j (succ (sh₂ i)) :: Δ.map Fm.shift
    have a := PrincipalRightPrimePowerConvolution.body_at (Γ := Δ₂)
      (sh₂ (sh q)) (sh₂ (sh l)) (sh₂ (sh K)) (sh₂ (sh p))
      (sh₂ (sh tpos)) (sh₂ (sh tneg)) (sh₂ (sh den)) (succ (sh₂ i)) (succ j)
    have b := cell_as_convolution_row (Γ := Δ₂)
      (sh₂ (sh q)) (sh₂ (sh l)) (sh₂ (sh K)) (sh₂ (sh p))
      (sh₂ (sh tpos)) (sh₂ (sh tneg)) (sh₂ (sh den)) (sh₂ i) j
    exact a.eqTrans b.eqSymm
  exact hrow.eqTrans (convolution_body_at (sh q) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) i).eqSymm

/-- The actual principal Euler product over positive pairs of product at most X approximates the log-weighted Dirichlet prefix. -/
theorem hyperbolic_product_at_cutoff_clock (q l floor p tpos tneg den X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den) :
    let K := cutoffClock X floor p tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (cutoffProduct q l K p tpos tneg den X)
      (cutoffDerivative q l K p tpos tneg den X) (X*rowBudget X (binaryLength X) l p) (unit p*unit l) :=
  distance_congr (convolution_as_hyperbolic_product q l _ p tpos tneg den X) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (summed_at_cutoff_clock q l floor p tpos tneg den X hq hp hden)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightEulerHyperbola
