import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialGridSchedule

/-! # Weighted errors on the computed rotation grid

The majorants and the scalar normalization are evaluated at the
original input x. They can be computed before the rotation grid
and the exponential order. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianExponentialPolynomialSum (family)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRelativeNormAlgebra (weightedErrors rotationTotal)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M x Q R : PTm n} {u g : PTm 2}

def weightBounds (u g : PTm 2) (M x R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    bounded (inst2 u (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift x)) (Syn.shift R))

ipra_subst weightBounds [Syn.shift_subst,Syn.subst_shift,subst_bounded,subst_inst2]

theorem stable_mass (g : PTm 2) (M x L v : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (stable g)) M (pairT L (pairT x v)) ≐ ap2 (sumF g) M x := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_inst2]
  exact stable_at g _ _ _ _

theorem stable_sum (b u : PTm 2) (M x L v : PTm n) :
    Γ ⊢[PRAAx] sum (qmul (stable (point b)) (stable u)) M (pairT L (pairT x v)) ≐
      sum (qmul (point b) u) M x := by
  ipra_qsum_congr [_hi] using [subst_pairT]
  simp only [inst2,subst_qmul]
  exact qmul_congr (stable_at (point b) _ _ _ _) (stable_at u _ _ _ _)

theorem sample_weighted_errors (a b C D : PTm 2) (m r N t : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (cap : Γ ⊢[PRAAx] weightBounds u g M x R) :
    let f := family a b C D
    let L := gridSize f m r N M x Q
    let s := input f m r N M x Q t
    Γ ⊢[PRAAx] weightedErrors (centers a b) (rotationTotal (sample f) tag)
      (stable u) (stable g) L M (pairT L s) (L*(num 3*one)) Q R := by
  dsimp only
  unfold weightedErrors
  ipra_enter [hi] with [hq] using [subst_pairT,subst_gridSize,subst_input,subst_inst2,
    PTm.subst_num,PTm.subst_mul]
  ipra_scope i sh Δ
  refine .andI ?_ (sample_total_error a b C D (sh m) (sh r) (sh N) (sh x) (sh t) hq hi)
  exact bound_congr (stable_at u _ _ _ _).eqSymm (stable_at g _ _ _ _).eqSymm
    (.eqRefl _) (cap.allOpen.wk.impE hi)

#print axioms stable_mass
#print axioms stable_sum
#print axioms sample_weighted_errors

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
