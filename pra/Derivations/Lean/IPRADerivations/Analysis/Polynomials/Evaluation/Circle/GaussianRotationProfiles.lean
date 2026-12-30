import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianDyadicApproximation
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianSharedOrbit
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFixedKernelError

/-! # A common rotation grid for a weighted list of polynomials

Choose one polynomial for each inner index. Each polynomial
may have different coefficients. The degree bound, rotation
precision and pointwise approximation tolerance are shared. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianBalancedRadiusSyntax (unit subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalRelativeNormAlgebra (rotationTotal rotationBody rotationTotal_at
  weightedErrors)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P t a f g C : PTm 2}
  {M x d k A Q D : PTm n}

def profiles (P t a f g C : PTm 2) (M x d k l A Q D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let atRow := fun r => inst2 r (var 0) (pairT (unit (succ (Syn.shift k))) (Syn.shift x))
    bounded (atRow a) (atRow g) (Syn.shift D) ⋏
    circleApprox (rotationBody P t) (atRow C) (Syn.shift d) (Syn.shift k) (Syn.shift l)
      (pairT (var 0) (Syn.shift x)) (atRow f) (Syn.shift A) (Syn.shift Q))

ipra_subst profiles [Syn.shift_subst,Syn.subst_shift,subst_bounded,subst_inst2,subst_pairT,
  subst_unit,PTm.subst_succ,subst_circleApprox]

theorem profile_errors (hq : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] lt d (unit (succ k)))
    (ha : Γ ⊢[PRAAx] le one A) :
    let N := unit (succ k)
    let l := sharedPrecision C M (pairT N x) d k Q
    (Γ ⊢[PRAAx] profiles P t a f g C M x d k l A Q D) →
    (Γ ⊢[PRAAx] weightedErrors f (rotationTotal P t) a g N M (pairT N x) (N*(num 3*A)) Q D) := by
  dsimp only
  intro h
  unfold weightedErrors
  ipra_enter [hi] with [hq,hd,ha] using [subst_inst2,subst_pairT,subst_unit,PTm.subst_succ,
    PTm.subst_num,PTm.subst_mul]
  have row := h.allOpen.wk.impE hi
  have approx := row.andE₂
  simp only [Syn.shift,subst_sharedPrecision,subst_pairT,subst_unit,PTm.subst_succ] at approx
  have loss := shared_loss C (pairT (unit (succ (Syn.shift k))) (Syn.shift x))
    (Syn.shift d) (Syn.shift k) (Syn.shift Q) ha hi
  exact .andI row.andE₁ (distance_congr (.eqRefl _) (rotationTotal_at P t _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (approximation_total hq hd (shared_fine _ _ _ _ _ _) loss approx))

#print axioms profile_errors

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
