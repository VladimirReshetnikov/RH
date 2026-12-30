import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialSampleMatrix
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianReproducingSum

/-! # Common factors at the center of the sample matrix

Each central row is the conjugate of the same reference sum times
the conjugate of a row scalar. Neither depends on the rotation grid
or the order of the exponential series. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianExponentialPolynomialSum (tableData)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalRelativeNormAlgebra (centralTerms)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reference (a : PTm 2) (N x : PTm n) := point (sum a N x)
def centers (a b : PTm 2) : PTm 2 :=
  let s := sndT (var 1)
  let N := sndT (fstT (sndT (sndT s)))
  qmul (reference a N (fstT s)) (stable (point b))

ipra_subst reference [subst_point,subst_sum]

theorem scalar_at (b : PTm 2) (i L x v : PTm n) :
    Γ ⊢[PRAAx] inst2 (stable (point b)) i (pairT L (pairT x v)) ≐ point (inst2 b i x) := by
  have e := stable_at (Γ := Γ) (point b) i L x v
  simpa only [inst2,subst_point] using e

theorem centers_at (a b : PTm 2) (m r K N x k l i L : PTm n) :
    Γ ⊢[PRAAx] inst2 (centers a b) i (pairT L (gridData m r K N x k l)) ≐
      qmul (reference a N x) (point (inst2 b i x)) := by
  simp only [centers,inst2,subst_qmul]
  refine qmul_congr ?_ (scalar_at b i L x (tableData m r K N (circleRows k l)))
  ipra_eval! [gridData,tableData,subst_reference]

theorem sample_centers (a b : PTm 2) (m r K N M x k l L : PTm n) :
    Γ ⊢[PRAAx] centralTerms (centers a b) (stable (point b)) M
      (pairT L (gridData m r K N x k l)) (reference a N x) := by
  unfold centralTerms
  ipra_enter [_hi] using [subst_gridData,subst_reference,subst_pairT,subst_inst2]
  ipra_scope i sh Δ
  exact (centers_at a b (sh m) (sh r) (sh K) (sh N) (sh x) (sh k) (sh l) i (sh L)).eqTrans
    (qmul_congr (.eqRefl _) (scalar_at b _ _ _ _).eqSymm)

#print axioms scalar_at
#print axioms centers_at
#print axioms sample_centers

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
