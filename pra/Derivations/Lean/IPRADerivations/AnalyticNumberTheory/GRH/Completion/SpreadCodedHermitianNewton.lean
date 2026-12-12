import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedMatrixAlgebra
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-! Variable-rank Hermitian Newton lifting step for coded Gaussian rational
tables of arbitrary size `N : PTm n`:
  1. `coded_hermitian_newton_step` (cleared-denominator):
     if `F* G' F = G + c E` with `G, E, A` self-adjoint, `d, c` real,
     and `A G = G A = d I`, then `F₁ = F (2d I - c A E)` satisfies
     `F₁* G' F₁ = 4d² G + c² (c E A E A E - 3d E A E)`.
  2. `coded_hermitian_newton_unit_step` (exact inverse `d = 1`):
     `F₁ = F (I - (c/2) A E)` preserves `G` identically with quadratic
     defect `c² ((c/4) E A E A E - (3/4) E A E)`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHermitianNewton

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFieldTactics (eq_of_reps_same qmul_represents_one_left qmul_represents_one_right)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalConjugation (point point_add point_mul point_one point_congr point_canonical
  point_represents native_one)
open GaussianRationalHorner (qadd qmul canonical ofGaussian ofGaussian_canonical ofGaussian_represents
  represents represents_congr represents_rescale canonical_unique qadd_canonical qmul_canonical
  qadd_represents qmul_represents positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qsub qsub_canonical qsub_represents)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr rescale_to subst_qone)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal_of_values re_add im_add re_sub im_sub re_mul im_mul re_scale im_scale
  re_one im_one)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId matAdd_at matSub_at matScale_at matId_at matAdd_congr matSub_congr
   matScale_congr matAdd_canonical matSub_canonical matId_canonical rightMap_canonical
   canonical_at canonical_of_self_adjoint rightMap_add_left rightMap_add_right rightMap_sub_left
   rightMap_sub_right rightMap_scale_left rightMap_scale_right rightMap_id_left rightMap_id_right
   matScale_mul matScale_one same_refl adjoint_id adjoint_sub adjoint_scale self_adjoint_sub
   self_adjoint_scale self_adjoint_sandwich subst_matAdd subst_matSub subst_matScale subst_matId)
open SpreadMatrixTrace (same row read flip chain pre post assoc star reverse_product subst_same)
open SpreadNeighborTraceForm (pull compose)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Small Rational Constants -/

def qtwo : PTm n := qadd qone qone
def qthree : PTm n := qadd qtwo qone
def qfour : PTm n := qadd qtwo qtwo
def qhalf : PTm n := ofGaussian ComplexLogarithmRemainder.oneCode two

ipra_subst qtwo
ipra_subst qthree
ipra_subst qfour
ipra_subst qhalf

theorem point_qtwo : Γ ⊢[PRAAx] point (qtwo : PTm n) ≐ qtwo :=
  (point_add qone qone).eqTrans (qadd_congr point_one point_one)

theorem point_qthree : Γ ⊢[PRAAx] point (qthree : PTm n) ≐ qthree :=
  (point_add qtwo qone).eqTrans (qadd_congr point_qtwo point_one)

theorem point_qhalf : Γ ⊢[PRAAx] point (qhalf : PTm n) ≐ qhalf :=
  canonical_unique _ _ _ _ (point_canonical _) (ofGaussian_canonical _ _ Common.one_le_two)
    Common.one_le_two
    (represents_congr (.eqRefl _) native_one (.eqRefl _)
      (point_represents _ _ two Common.one_le_two (ofGaussian_represents _ _ Common.one_le_two)))
    (ofGaussian_represents _ _ Common.one_le_two)

theorem qhalf_canonical : Γ ⊢[PRAAx] canonical (qhalf : PTm n) :=
  ofGaussian_canonical _ _ Common.one_le_two

/-! ## Newton Correction and Defect Operators -/

def quad (A E N : PTm n) : PTm n := rightMap E (rightMap A E N N N) N N N
def cubic (A E N : PTm n) : PTm n := rightMap E (rightMap A (quad A E N) N N N) N N N

def correct (A E F d c N : PTm n) : PTm n :=
  rightMap F
    (matSub (matScale (qmul qtwo d) (matId N) N N) (matScale c (rightMap A E N N N) N N) N N) N N N

def nextDefect (A E d c N : PTm n) : PTm n :=
  matSub (matScale c (cubic A E N) N N) (matScale (qmul qthree d) (quad A E N) N N) N N

def unitCorrect (A E F c N : PTm n) : PTm n :=
  rightMap F
    (matSub (matId N) (matScale (qmul qhalf c) (rightMap A E N N N) N N) N N) N N N

def unitNextDefect (A E c N : PTm n) : PTm n :=
  matSub (matScale (qmul (qmul qhalf qhalf) c) (cubic A E N) N N)
    (matScale (qmul qthree (qmul qhalf qhalf)) (quad A E N) N N) N N

ipra_subst quad
ipra_subst cubic
ipra_subst correct
ipra_subst nextDefect
ipra_subst unitCorrect
ipra_subst unitNextDefect

/-! ## Self-Adjointness and Product Helpers -/

theorem quad_self_adjoint {A E N : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N) :
    Γ ⊢[PRAAx] same (adjoint (quad A E N) N N) (quad A E N) N N :=
  self_adjoint_sandwich hA hE

theorem cubic_self_adjoint {A E N : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N) :
    Γ ⊢[PRAAx] same (adjoint (cubic A E N) N N) (cubic A E N) N N := by
  have hQ := quad_self_adjoint hA hE
  have step1 := reverse_product (Γ := Γ) E (rightMap A (quad A E N) N N N) N N N
  have step2 := pre (adjoint (rightMap A (quad A E N) N N N) N N) N hE
  have step3 := post E N (chain (reverse_product A (quad A E N) N N N)
    (chain (post (adjoint A N N) N hQ) (pre (quad A E N) N hA)))
  have r1 := post (Γ := Γ) E N (assoc E (rightMap A E N N N) A N N N N)
  have r2 := post (Γ := Γ) E N (pre E N (assoc A E A N N N N))
  have r3 := assoc (Γ := Γ) E (rightMap A (rightMap E A N N N) N N N) E N N N N
  have r4 := pre (Γ := Γ) E N (assoc A (rightMap E A N N N) E N N N N)
  have r5 := pre (Γ := Γ) E N (pre A N (assoc E A E N N N N))
  exact chain step1 (chain step2 (chain step3 (chain r1 (chain r2 (chain r3 (chain r4 r5))))))

theorem nextDefect_self_adjoint {A E d c N : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hd : Γ ⊢[PRAAx] point d ≐ d) (hc : Γ ⊢[PRAAx] point c ≐ c) :
    Γ ⊢[PRAAx] same (adjoint (nextDefect A E d c N) N N) (nextDefect A E d c N) N N :=
  self_adjoint_sub
    (self_adjoint_scale hc (cubic_self_adjoint hA hE))
    (self_adjoint_scale ((point_mul qthree d).eqTrans (qmul_congr point_qthree hd))
      (quad_self_adjoint hA hE))

theorem unitNextDefect_self_adjoint {A E c N : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hc : Γ ⊢[PRAAx] point c ≐ c) :
    Γ ⊢[PRAAx] same (adjoint (unitNextDefect A E c N) N N) (unitNextDefect A E c N) N N := by
  have hhh : Γ ⊢[PRAAx] point (qmul qhalf qhalf) ≐ qmul qhalf qhalf :=
    (point_mul qhalf qhalf).eqTrans (qmul_congr point_qhalf point_qhalf)
  exact self_adjoint_sub
    (self_adjoint_scale ((point_mul _ c).eqTrans (qmul_congr hhh hc)) (cubic_self_adjoint hA hE))
    (self_adjoint_scale ((point_mul qthree _).eqTrans (qmul_congr point_qthree hhh))
      (quad_self_adjoint hA hE))

theorem pull_congr {T T' X X' N : PTm n}
    (ht : Γ ⊢[PRAAx] same T T' N N) (hx : Γ ⊢[PRAAx] same X X' N N) :
    Γ ⊢[PRAAx] same (pull T X N) (pull T' X' N) N N :=
  chain (pre (adjoint X N N) N (post X N ht))
    (chain (pre (adjoint X N N) N (pre T' N hx)) (post (rightMap T' X' N N N) N (star hx)))

private theorem mul_EA_G {G A E d N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale d (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (rightMap (rightMap E A N N N) G N N N) (matScale d E N N) N N := by
  have h1 := assoc (Γ := Γ) E A G N N N N
  have h2 := pre E N hAG
  have h3 := rightMap_scale_right (Γ := Γ) d E (matId N) N N N
  have h4 := matScale_congr (.eqRefl d) (rightMap_id_right E N N (canonical_of_self_adjoint hE))
  exact chain h1 (chain h2 (chain h3 h4))

private theorem mul_EA_E (A E N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (rightMap E A N N N) E N N N) (quad A E N) N N :=
  assoc E A E N N N N

private theorem mul_EA_quad (A E N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (rightMap E A N N N) (quad A E N) N N N) (cubic A E N) N N :=
  assoc E A (quad A E N) N N N N

/-! ## Compact Scalar Algebra Helpers -/

private theorem qone_rep :
    Γ ⊢[PRAAx] represents (qone : PTm n) ComplexLogarithmRemainder.oneCode one :=
  ofGaussian_represents _ _ (le_refl one)

private theorem qtwo_rep :
    Γ ⊢[PRAAx] represents (qtwo : PTm n)
      (ComplexLogarithmRemainder.add ComplexLogarithmRemainder.oneCode ComplexLogarithmRemainder.oneCode)
      one :=
  qadd_represents _ _ _ _ one (le_refl one) qone_rep qone_rep

private theorem qthree_rep :
    Γ ⊢[PRAAx] represents (qthree : PTm n)
      (ComplexLogarithmRemainder.add
        (ComplexLogarithmRemainder.add ComplexLogarithmRemainder.oneCode ComplexLogarithmRemainder.oneCode)
        ComplexLogarithmRemainder.oneCode) one :=
  qadd_represents _ _ _ _ one (le_refl one) qtwo_rep qone_rep

private theorem qfour_rep :
    Γ ⊢[PRAAx] represents (qfour : PTm n)
      (ComplexLogarithmRemainder.add
        (ComplexLogarithmRemainder.add ComplexLogarithmRemainder.oneCode ComplexLogarithmRemainder.oneCode)
        (ComplexLogarithmRemainder.add ComplexLogarithmRemainder.oneCode ComplexLogarithmRemainder.oneCode))
      one :=
  qadd_represents _ _ _ _ one (le_refl one) qtwo_rep qtwo_rep

private theorem qhalf_rep :
    Γ ⊢[PRAAx] represents (qhalf : PTm n) ComplexLogarithmRemainder.oneCode two :=
  ofGaussian_represents _ _ Common.one_le_two

private theorem qmul_sub (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qsub b c) ≐ qsub (qmul a b) (qmul a c) := by
  let E := rawDen a * rawDen b * rawDen c
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _
    (positive_product _ _ (raw_den_positive a) (raw_den_positive b)) (raw_den_positive c)
  have ha := rescale_to a (rawGaussian a) (rawDen a) (rawDen b * rawDen c) E (raw_represents (Γ := Γ) a)
    (by unfold E; ipra_ring)
  have hb := rescale_to b (rawGaussian b) (rawDen b) (rawDen a * rawDen c) E (raw_represents (Γ := Γ) b)
    (by unfold E; ipra_ring)
  have hc := rescale_to c (rawGaussian c) (rawDen c) (rawDen a * rawDen b) E (raw_represents (Γ := Γ) c)
    (by unfold E; ipra_ring)
  have hL := qmul_represents _ _ _ _ _ _ hE hE ha (qsub_represents _ _ _ _ _ hE hb hc)
  have hR := qsub_represents _ _ _ _ _ (positive_product E E hE hE)
    (qmul_represents _ _ _ _ _ _ hE hE ha hb) (qmul_represents _ _ _ _ _ _ hE hE ha hc)
  refine eq_of_reps_same (qmul_canonical _ _) (qsub_canonical _ _) (positive_product E E hE hE) hL hR ?_
  apply equal_of_values <;> simp only [re_mul, im_mul, re_sub, im_sub] <;> ring

private theorem qmul_qtwo_left (x : PTm n) : Γ ⊢[PRAAx] qmul qtwo x ≐ qadd x x := by
  have d := raw_den_positive (Γ := Γ) x
  have hL := qmul_represents_one_left d qtwo_rep (raw_represents (Γ := Γ) x)
  have hR := qadd_represents _ _ _ _ (rawDen x) d (raw_represents (Γ := Γ) x) (raw_represents (Γ := Γ) x)
  refine eq_of_reps_same (qmul_canonical _ _) (qadd_canonical _ _) d hL hR ?_
  apply equal_of_values <;> simp only [re_mul, im_mul, re_add, im_add, re_one, im_one] <;> ring

private theorem qmul_qthree_left (x : PTm n) : Γ ⊢[PRAAx] qmul qthree x ≐ qadd (qadd x x) x := by
  have d := raw_den_positive (Γ := Γ) x
  have hL := qmul_represents_one_left d qthree_rep (raw_represents (Γ := Γ) x)
  have hR := qadd_represents _ _ _ _ (rawDen x) d
    (qadd_represents _ _ _ _ (rawDen x) d (raw_represents (Γ := Γ) x) (raw_represents (Γ := Γ) x))
    (raw_represents (Γ := Γ) x)
  refine eq_of_reps_same (qmul_canonical _ _) (qadd_canonical _ _) d hL hR ?_
  apply equal_of_values <;> simp only [re_mul, im_mul, re_add, im_add, re_one, im_one] <;> ring

private theorem qmul_qtwo_qtwo : Γ ⊢[PRAAx] qmul (qtwo : PTm n) qtwo ≐ qfour := by
  have d := le_refl (Γ := Γ) (one : PTm n)
  have hL := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul one)
    (qmul_represents _ _ _ _ one one d d qtwo_rep qtwo_rep)
  refine eq_of_reps_same (qmul_canonical _ _) (qadd_canonical _ _) d hL qfour_rep ?_
  apply equal_of_values <;> simp only [re_mul, im_mul, re_add, im_add, re_one, im_one] <;> ring

private theorem qmul_qhalf_two_one_sub (x y : PTm n) :
    Γ ⊢[PRAAx] qmul qhalf (qsub (qmul (qmul qtwo qone) x) y) ≐ qsub x (qmul qhalf y) := by
  let E := rawDen x * rawDen y
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (raw_den_positive x) (raw_den_positive y)
  have h2E := positive_product two E Common.one_le_two hE
  have hx := rescale_to x (rawGaussian x) (rawDen x) (rawDen y) E (raw_represents (Γ := Γ) x) (.eqRefl _)
  have hy := rescale_to y (rawGaussian y) (rawDen y) (rawDen x) E (raw_represents (Γ := Γ) y) (mul_comm _ _)
  have h21 := qmul_represents_one_left (Γ := Γ) (le_refl one) qtwo_rep qone_rep
  have hL := qmul_represents _ _ _ _ two E Common.one_le_two hE qhalf_rep
    (qsub_represents _ _ _ _ E hE (qmul_represents_one_left hE h21 hx) hy)
  have hRx := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm E two)
    (represents_rescale _ _ E two hx)
  have hR := qsub_represents _ _ _ _ (two * E) h2E hRx
    (qmul_represents _ _ _ _ two E Common.one_le_two hE qhalf_rep hy)
  refine eq_of_reps_same (qmul_canonical _ _) (qsub_canonical _ _) h2E hL hR ?_
  apply equal_of_values <;>
    simp only [two, Q.mk_succ, Q.mk_zero, map_zero, map_add, map_one, re_mul, im_mul, re_sub,
      im_sub, re_add, im_add, re_scale, im_scale, re_one, im_one] <;> ring

private theorem qmul_qhalf_sq_four_add (g z : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul qhalf qhalf) (qadd (qmul (qmul qfour (qmul qone qone)) g) z) ≐
      qadd g (qmul (qmul qhalf qhalf) z) := by
  let E := rawDen g * rawDen z
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (raw_den_positive g) (raw_den_positive z)
  have hT2 := positive_product (Γ := Γ) two two Common.one_le_two Common.one_le_two
  have hT2E := positive_product (two * two) E hT2 hE
  have hg := rescale_to g (rawGaussian g) (rawDen g) (rawDen z) E (raw_represents (Γ := Γ) g) (.eqRefl _)
  have hz := rescale_to z (rawGaussian z) (rawDen z) (rawDen g) E (raw_represents (Γ := Γ) z) (mul_comm _ _)
  have hhh := qmul_represents (Γ := Γ) _ _ _ _ two two Common.one_le_two Common.one_le_two qhalf_rep qhalf_rep
  have h11 := qmul_represents_one_left (Γ := Γ) (le_refl one) qone_rep qone_rep
  have h411 := qmul_represents_one_left (Γ := Γ) (le_refl one) qfour_rep h11
  have hL := qmul_represents _ _ _ _ (two * two) E hT2 hE hhh
    (qadd_represents _ _ _ _ E hE (qmul_represents_one_left hE h411 hg) hz)
  have hRg := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm E (two * two))
    (represents_rescale _ _ E (two * two) hg)
  have hR := qadd_represents _ _ _ _ ((two * two) * E) hT2E hRg
    (qmul_represents _ _ _ _ (two * two) E hT2 hE hhh hz)
  refine eq_of_reps_same (qmul_canonical _ _) (qadd_canonical _ _) hT2E hL hR ?_
  apply equal_of_values <;>
    simp only [two, Q.mk_succ, Q.mk_zero, Q.mk_mul, map_zero, map_add, map_mul, map_one, re_mul,
      im_mul, re_add, im_add, re_scale, im_scale, re_one, im_one] <;> ring

private theorem qmul_qhalf_sq_three_one :
    Γ ⊢[PRAAx] qmul (qmul qhalf qhalf) (qmul qthree qone) ≐ qmul qthree (qmul (qhalf : PTm n) qhalf) := by
  have hT2 := positive_product (Γ := Γ) two two Common.one_le_two Common.one_le_two
  have hhh := qmul_represents (Γ := Γ) _ _ _ _ two two Common.one_le_two Common.one_le_two qhalf_rep qhalf_rep
  have h31 := qmul_represents_one_left (Γ := Γ) (le_refl one) qthree_rep qone_rep
  have hL := qmul_represents_one_right hT2 hhh h31
  have hR := qmul_represents_one_left hT2 qthree_rep hhh
  refine eq_of_reps_same (qmul_canonical _ _) (qmul_canonical _ _) hT2 hL hR ?_
  apply equal_of_values <;> simp only [re_mul, im_mul, re_add, im_add, re_one, im_one] <;> ring

private theorem lin_step1 (a x y : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd a (qadd x x)) (qadd x y) ≐ qadd a (qsub x y) := by
  let E := rawDen a * rawDen x * rawDen y
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _
    (positive_product _ _ (raw_den_positive a) (raw_den_positive x)) (raw_den_positive y)
  have ha := rescale_to a (rawGaussian a) (rawDen a) (rawDen x * rawDen y) E (raw_represents (Γ := Γ) a)
    (by unfold E; ipra_ring)
  have hx := rescale_to x (rawGaussian x) (rawDen x) (rawDen a * rawDen y) E (raw_represents (Γ := Γ) x)
    (by unfold E; ipra_ring)
  have hy := rescale_to y (rawGaussian y) (rawDen y) (rawDen a * rawDen x) E (raw_represents (Γ := Γ) y)
    (by unfold E; ipra_ring)
  have hL := qsub_represents _ _ _ _ E hE
    (qadd_represents _ _ _ _ E hE ha (qadd_represents _ _ _ _ E hE hx hx))
    (qadd_represents _ _ _ _ E hE hx hy)
  have hR := qadd_represents _ _ _ _ E hE ha (qsub_represents _ _ _ _ E hE hx hy)
  refine eq_of_reps_same (qsub_canonical _ _) (qadd_canonical _ _) hE hL hR ?_
  apply equal_of_values <;> simp only [re_sub, im_sub, re_add, im_add] <;> ring

private theorem lin_step2 (g e q cub : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd g (qsub e (qadd q q))) (qadd e (qsub q cub)) ≐
      qadd g (qsub cub (qadd (qadd q q) q)) := by
  let E := rawDen g * rawDen e * rawDen q * rawDen cub
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _
    (positive_product _ _ (positive_product _ _ (raw_den_positive g) (raw_den_positive e))
      (raw_den_positive q)) (raw_den_positive cub)
  have hg := rescale_to g (rawGaussian g) (rawDen g) (rawDen e * rawDen q * rawDen cub) E
    (raw_represents (Γ := Γ) g) (by unfold E; ipra_ring)
  have he := rescale_to e (rawGaussian e) (rawDen e) (rawDen g * rawDen q * rawDen cub) E
    (raw_represents (Γ := Γ) e) (by unfold E; ipra_ring)
  have hq := rescale_to q (rawGaussian q) (rawDen q) (rawDen g * rawDen e * rawDen cub) E
    (raw_represents (Γ := Γ) q) (by unfold E; ipra_ring)
  have hcub := rescale_to cub (rawGaussian cub) (rawDen cub) (rawDen g * rawDen e * rawDen q) E
    (raw_represents (Γ := Γ) cub) (by unfold E; ipra_ring)
  have hL := qsub_represents _ _ _ _ E hE
    (qadd_represents _ _ _ _ E hE hg
      (qsub_represents _ _ _ _ E hE he (qadd_represents _ _ _ _ E hE hq hq)))
    (qadd_represents _ _ _ _ E hE he (qsub_represents _ _ _ _ E hE hq hcub))
  have hR := qadd_represents _ _ _ _ E hE hg
    (qsub_represents _ _ _ _ E hE hcub
      (qadd_represents _ _ _ _ E hE (qadd_represents _ _ _ _ E hE hq hq) hq))
  refine eq_of_reps_same (qsub_canonical _ _) (qadd_canonical _ _) hE hL hR ?_
  apply equal_of_values <;> simp only [re_sub, im_sub, re_add, im_add] <;> ring

private theorem scalar_step1 (d c g e q : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul (qmul qtwo d) (qadd g (qmul c e)))
      (qadd (qmul c (qmul d e)) (qmul c (qmul c q))) ≐
      qadd (qmul (qmul qtwo d) g) (qsub (qmul (qmul d c) e) (qmul (qmul c c) q)) := by
  let a := qmul (qmul qtwo d) g
  let x := qmul (qmul d c) e
  let y := qmul (qmul c c) q
  have h1a : Γ ⊢[PRAAx] qmul (qmul qtwo d) (qmul c e) ≐ qadd x x :=
    ((qmul_associative qtwo d (qmul c e)).eqTrans
      (qmul_congr (.eqRefl qtwo) (qmul_associative d c e).eqSymm)).eqTrans (qmul_qtwo_left x)
  have hL1 : Γ ⊢[PRAAx] qmul (qmul qtwo d) (qadd g (qmul c e)) ≐ qadd a (qadd x x) :=
    (qmul_add (qmul qtwo d) g (qmul c e)).eqTrans (qadd_congr (.eqRefl a) h1a)
  have h2a : Γ ⊢[PRAAx] qmul c (qmul d e) ≐ x :=
    (qmul_associative c d e).eqSymm.eqTrans (qmul_congr (qmul_commutative c d) (.eqRefl e))
  have hL2 : Γ ⊢[PRAAx] qadd (qmul c (qmul d e)) (qmul c (qmul c q)) ≐ qadd x y :=
    qadd_congr h2a (qmul_associative c c q).eqSymm
  exact (qsub_congr hL1 hL2).eqTrans (lin_step1 a x y)

private theorem scalar_step2 (d c g e q cub : PTm n) :
    Γ ⊢[PRAAx] qsub
      (qmul (qmul qtwo d) (qadd (qmul (qmul qtwo d) g) (qsub (qmul (qmul d c) e) (qmul (qmul c c) q))))
      (qmul c (qadd (qmul (qmul qtwo d) (qmul d e)) (qsub (qmul (qmul d c) q) (qmul (qmul c c) cub)))) ≐
      qadd (qmul (qmul qfour (qmul d d)) g) (qmul (qmul c c) (qsub (qmul c cub) (qmul (qmul qthree d) q))) := by
  let g' := qmul (qmul qfour (qmul d d)) g
  let e' := qmul qtwo (qmul (qmul d d) (qmul c e))
  let q' := qmul (qmul c c) (qmul d q)
  let cub' := qmul (qmul c c) (qmul c cub)
  have ha1 : Γ ⊢[PRAAx] qmul (qmul qtwo d) (qmul (qmul qtwo d) g) ≐ g' :=
    ((qmul_associative (qmul qtwo d) (qmul qtwo d) g).eqSymm.eqTrans
      (qmul_congr (qmul_shuffle qtwo d qtwo d) (.eqRefl g))).eqTrans
      (qmul_congr (qmul_congr qmul_qtwo_qtwo (.eqRefl (qmul d d))) (.eqRefl g))
  have ha2 : Γ ⊢[PRAAx] qmul (qmul qtwo d) (qmul (qmul d c) e) ≐ e' :=
    (qmul_associative qtwo d (qmul (qmul d c) e)).eqTrans
      (qmul_congr (.eqRefl qtwo) ((qmul_congr (.eqRefl d) (qmul_associative d c e)).eqTrans
        (qmul_associative d d (qmul c e)).eqSymm))
  have ha3 : Γ ⊢[PRAAx] qmul (qmul qtwo d) (qmul (qmul c c) q) ≐ qadd q' q' := by
    have hdccq : Γ ⊢[PRAAx] qmul d (qmul (qmul c c) q) ≐ q' :=
      ((qmul_associative d (qmul c c) q).eqSymm.eqTrans
        (qmul_congr (qmul_commutative d (qmul c c)) (.eqRefl q))).eqTrans
        (qmul_associative (qmul c c) d q)
    exact ((qmul_associative qtwo d (qmul (qmul c c) q)).eqTrans
      (qmul_congr (.eqRefl qtwo) hdccq)).eqTrans (qmul_qtwo_left q')
  have hA : Γ ⊢[PRAAx] qmul (qmul qtwo d)
      (qadd (qmul (qmul qtwo d) g) (qsub (qmul (qmul d c) e) (qmul (qmul c c) q))) ≐
      qadd g' (qsub e' (qadd q' q')) :=
    (qmul_add (qmul qtwo d) (qmul (qmul qtwo d) g) (qsub (qmul (qmul d c) e) (qmul (qmul c c) q))).eqTrans
      (qadd_congr ha1 ((qmul_sub (qmul qtwo d) (qmul (qmul d c) e) (qmul (qmul c c) q)).eqTrans
        (qsub_congr ha2 ha3)))
  have hb1 : Γ ⊢[PRAAx] qmul c (qmul (qmul qtwo d) (qmul d e)) ≐ e' :=
    ((((qmul_associative c (qmul qtwo d) (qmul d e)).eqSymm.eqTrans
      (qmul_congr (qmul_commutative c (qmul qtwo d)) (.eqRefl (qmul d e)))).eqTrans
      (qmul_congr (qmul_associative qtwo d c) (.eqRefl (qmul d e)))).eqTrans
      (qmul_associative qtwo (qmul d c) (qmul d e))).eqTrans
      (qmul_congr (.eqRefl qtwo) (qmul_shuffle d c d e))
  have hb2 : Γ ⊢[PRAAx] qmul c (qmul (qmul d c) q) ≐ q' :=
    (((qmul_associative c (qmul d c) q).eqSymm.eqTrans
      (qmul_congr (qmul_congr (.eqRefl c) (qmul_commutative d c)) (.eqRefl q))).eqTrans
      (qmul_congr (qmul_associative c c d).eqSymm (.eqRefl q))).eqTrans
      (qmul_associative (qmul c c) d q)
  have hb3 : Γ ⊢[PRAAx] qmul c (qmul (qmul c c) cub) ≐ cub' :=
    ((qmul_associative c (qmul c c) cub).eqSymm.eqTrans
      (qmul_congr (qmul_commutative c (qmul c c)) (.eqRefl cub))).eqTrans
      (qmul_associative (qmul c c) c cub)
  have hB : Γ ⊢[PRAAx] qmul c
      (qadd (qmul (qmul qtwo d) (qmul d e)) (qsub (qmul (qmul d c) q) (qmul (qmul c c) cub))) ≐
      qadd e' (qsub q' cub') :=
    (qmul_add c (qmul (qmul qtwo d) (qmul d e)) (qsub (qmul (qmul d c) q) (qmul (qmul c c) cub))).eqTrans
      (qadd_congr hb1 ((qmul_sub c (qmul (qmul d c) q) (qmul (qmul c c) cub)).eqTrans
        (qsub_congr hb2 hb3)))
  have hrq : Γ ⊢[PRAAx] qmul (qmul c c) (qmul (qmul qthree d) q) ≐ qadd (qadd q' q') q' :=
    ((((qmul_congr (.eqRefl (qmul c c)) (qmul_associative qthree d q)).eqTrans
      (qmul_associative (qmul c c) qthree (qmul d q)).eqSymm).eqTrans
      (qmul_congr (qmul_commutative (qmul c c) qthree) (.eqRefl (qmul d q)))).eqTrans
      (qmul_associative qthree (qmul c c) (qmul d q))).eqTrans (qmul_qthree_left q')
  have hRHS : Γ ⊢[PRAAx] qadd g' (qmul (qmul c c) (qsub (qmul c cub) (qmul (qmul qthree d) q))) ≐
      qadd g' (qsub cub' (qadd (qadd q' q') q')) :=
    qadd_congr (.eqRefl g') ((qmul_sub (qmul c c) (qmul c cub) (qmul (qmul qthree d) q)).eqTrans
      (qsub_congr (.eqRefl cub') hrq))
  exact ((qsub_congr hA hB).eqTrans (lin_step2 g' e' q' cub')).eqTrans hRHS.eqSymm

private theorem scalar_unit_half (c ae cid : PTm n) :
    Γ ⊢[PRAAx] qmul qhalf (qsub (qmul (qmul qtwo qone) cid) (qmul c ae)) ≐
      qsub cid (qmul (qmul qhalf c) ae) :=
  (qmul_qhalf_two_one_sub cid (qmul c ae)).eqTrans
    (qsub_congr (.eqRefl cid) (qmul_associative qhalf c ae).eqSymm)

private theorem scalar_unit_res (c g q cub : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul qhalf qhalf)
      (qadd (qmul (qmul qfour (qmul qone qone)) g)
        (qmul (qmul c c) (qsub (qmul c cub) (qmul (qmul qthree qone) q)))) ≐
      qadd g (qmul (qmul c c)
        (qsub (qmul (qmul (qmul qhalf qhalf) c) cub) (qmul (qmul qthree (qmul qhalf qhalf)) q))) := by
  let hh := qmul (qhalf : PTm n) qhalf
  let d := qsub (qmul c cub) (qmul (qmul qthree qone) q)
  have h1 := qmul_qhalf_sq_four_add (Γ := Γ) g (qmul (qmul c c) d)
  have h2 : Γ ⊢[PRAAx] qmul hh (qmul (qmul c c) d) ≐ qmul (qmul c c) (qmul hh d) :=
    ((qmul_associative hh (qmul c c) d).eqSymm.eqTrans
      (qmul_congr (qmul_commutative hh (qmul c c)) (.eqRefl d))).eqTrans
      (qmul_associative (qmul c c) hh d)
  have h3 : Γ ⊢[PRAAx] qmul hh d ≐
      qsub (qmul (qmul hh c) cub) (qmul (qmul qthree hh) q) :=
    (qmul_sub hh (qmul c cub) (qmul (qmul qthree qone) q)).eqTrans
      (qsub_congr (qmul_associative hh c cub).eqSymm
        ((qmul_associative hh (qmul qthree qone) q).eqSymm.eqTrans
          (qmul_congr qmul_qhalf_sq_three_one (.eqRefl q))))
  exact h1.eqTrans (qadd_congr (.eqRefl g) (h2.eqTrans (qmul_congr (.eqRefl (qmul c c)) h3)))

private theorem step_right_entry {d c G E Q N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell
      (matSub (matScale (qmul qtwo d) (matAdd G (matScale c E N N) N N) N N)
        (matAdd (matScale c (matScale d E N N) N N) (matScale c (matScale c Q N N) N N) N N) N N) i j ≐
      cell (matAdd (matScale (qmul qtwo d) G N N)
        (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N) i j := by
  have hL1 := (matScale_at (qmul qtwo d) (matAdd G (matScale c E N N) N N) N N i j hi hj).eqTrans
    (qmul_congr (.eqRefl _) ((matAdd_at G (matScale c E N N) N N i j hi hj).eqTrans
      (qadd_congr (.eqRefl _) (matScale_at c E N N i j hi hj))))
  have hL2 := (matAdd_at (matScale c (matScale d E N N) N N) (matScale c (matScale c Q N N) N N) N N i j hi hj).eqTrans
    (qadd_congr
      ((matScale_at c (matScale d E N N) N N i j hi hj).eqTrans (qmul_congr (.eqRefl _) (matScale_at d E N N i j hi hj)))
      ((matScale_at c (matScale c Q N N) N N i j hi hj).eqTrans (qmul_congr (.eqRefl _) (matScale_at c Q N N i j hi hj))))
  have hL := (matSub_at (matScale (qmul qtwo d) (matAdd G (matScale c E N N) N N) N N)
      (matAdd (matScale c (matScale d E N N) N N) (matScale c (matScale c Q N N) N N) N N) N N i j hi hj).eqTrans
    (qsub_congr hL1 hL2)
  have hR := (matAdd_at (matScale (qmul qtwo d) G N N)
      (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N i j hi hj).eqTrans
    (qadd_congr (matScale_at (qmul qtwo d) G N N i j hi hj)
      ((matSub_at (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N i j hi hj).eqTrans
        (qsub_congr (matScale_at (qmul d c) E N N i j hi hj) (matScale_at (qmul c c) Q N N i j hi hj))))
  exact hL.eqTrans ((scalar_step1 d c (cell G i j) (cell E i j) (cell Q i j)).eqTrans hR.eqSymm)

private theorem step_right_simplify (d c G E Q N : PTm n) :
    Γ ⊢[PRAAx] same
      (matSub (matScale (qmul qtwo d) (matAdd G (matScale c E N N) N N) N N)
        (matAdd (matScale c (matScale d E N N) N N) (matScale c (matScale c Q N N) N N) N N) N N)
      (matAdd (matScale (qmul qtwo d) G N N)
        (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N) N N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matSub,subst_matAdd,subst_matScale,subst_qtwo]
  exact step_right_entry hi hj

private theorem step_final_entry {d c G E Q Cub N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell
      (matSub
        (matScale (qmul qtwo d)
          (matAdd (matScale (qmul qtwo d) G N N)
            (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N) N N)
        (matScale c
          (matAdd (matScale (qmul qtwo d) (matScale d E N N) N N)
            (matSub (matScale (qmul d c) Q N N) (matScale (qmul c c) Cub N N) N N) N N) N N)
        N N) i j ≐
      cell (matAdd (matScale (qmul qfour (qmul d d)) G N N)
        (matScale (qmul c c) (matSub (matScale c Cub N N) (matScale (qmul qthree d) Q N N) N N) N N)
        N N) i j := by
  have hL1 := (matScale_at (qmul qtwo d)
      (matAdd (matScale (qmul qtwo d) G N N)
        (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N) N N i j hi hj).eqTrans
    (qmul_congr (.eqRefl _) ((matAdd_at (matScale (qmul qtwo d) G N N)
        (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N i j hi hj).eqTrans
      (qadd_congr (matScale_at (qmul qtwo d) G N N i j hi hj)
        ((matSub_at (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N i j hi hj).eqTrans
          (qsub_congr (matScale_at (qmul d c) E N N i j hi hj) (matScale_at (qmul c c) Q N N i j hi hj))))))
  have hL2 := (matScale_at c
      (matAdd (matScale (qmul qtwo d) (matScale d E N N) N N)
        (matSub (matScale (qmul d c) Q N N) (matScale (qmul c c) Cub N N) N N) N N) N N i j hi hj).eqTrans
    (qmul_congr (.eqRefl _) ((matAdd_at (matScale (qmul qtwo d) (matScale d E N N) N N)
        (matSub (matScale (qmul d c) Q N N) (matScale (qmul c c) Cub N N) N N) N N i j hi hj).eqTrans
      (qadd_congr
        ((matScale_at (qmul qtwo d) (matScale d E N N) N N i j hi hj).eqTrans
          (qmul_congr (.eqRefl _) (matScale_at d E N N i j hi hj)))
        ((matSub_at (matScale (qmul d c) Q N N) (matScale (qmul c c) Cub N N) N N i j hi hj).eqTrans
          (qsub_congr (matScale_at (qmul d c) Q N N i j hi hj) (matScale_at (qmul c c) Cub N N i j hi hj))))))
  have hL := (matSub_at _ _ N N i j hi hj).eqTrans (qsub_congr hL1 hL2)
  have hR := (matAdd_at (matScale (qmul qfour (qmul d d)) G N N)
      (matScale (qmul c c) (matSub (matScale c Cub N N) (matScale (qmul qthree d) Q N N) N N) N N)
      N N i j hi hj).eqTrans
    (qadd_congr (matScale_at (qmul qfour (qmul d d)) G N N i j hi hj)
      ((matScale_at (qmul c c) (matSub (matScale c Cub N N) (matScale (qmul qthree d) Q N N) N N)
          N N i j hi hj).eqTrans
        (qmul_congr (.eqRefl _) ((matSub_at (matScale c Cub N N) (matScale (qmul qthree d) Q N N)
            N N i j hi hj).eqTrans
          (qsub_congr (matScale_at c Cub N N i j hi hj) (matScale_at (qmul qthree d) Q N N i j hi hj))))))
  exact hL.eqTrans
    ((scalar_step2 d c (cell G i j) (cell E i j) (cell Q i j) (cell Cub i j)).eqTrans hR.eqSymm)

private theorem step_final_simplify (d c G E Q Cub N : PTm n) :
    Γ ⊢[PRAAx] same
      (matSub
        (matScale (qmul qtwo d)
          (matAdd (matScale (qmul qtwo d) G N N)
            (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N) N N)
        (matScale c
          (matAdd (matScale (qmul qtwo d) (matScale d E N N) N N)
            (matSub (matScale (qmul d c) Q N N) (matScale (qmul c c) Cub N N) N N) N N) N N)
        N N)
      (matAdd (matScale (qmul qfour (qmul d d)) G N N)
        (matScale (qmul c c) (matSub (matScale c Cub N N) (matScale (qmul qthree d) Q N N) N N) N N)
        N N) N N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matSub,subst_matAdd,subst_matScale,subst_qtwo,subst_qthree,subst_qfour]
  exact step_final_entry hi hj

private theorem unit_half_entry {c AE N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matSub (matId N) (matScale (qmul qhalf c) AE N N) N N) i j ≐
      cell (matScale qhalf
        (matSub (matScale (qmul qtwo qone) (matId N) N N) (matScale c AE N N) N N) N N) i j := by
  have hL := (matSub_at (matId N) (matScale (qmul qhalf c) AE N N) N N i j hi hj).eqTrans
    (qsub_congr (.eqRefl _) (matScale_at (qmul qhalf c) AE N N i j hi hj))
  have hR := (matScale_at qhalf
      (matSub (matScale (qmul qtwo qone) (matId N) N N) (matScale c AE N N) N N) N N i j hi hj).eqTrans
    (qmul_congr (.eqRefl _) ((matSub_at (matScale (qmul qtwo qone) (matId N) N N)
        (matScale c AE N N) N N i j hi hj).eqTrans
      (qsub_congr (matScale_at (qmul qtwo qone) (matId N) N N i j hi hj) (matScale_at c AE N N i j hi hj))))
  exact hL.eqTrans ((scalar_unit_half c (cell AE i j) (cell (matId N) i j)).eqSymm.eqTrans hR.eqSymm)

private theorem unit_half_simplify (c AE N : PTm n) :
    Γ ⊢[PRAAx] same (matSub (matId N) (matScale (qmul qhalf c) AE N N) N N)
      (matScale qhalf
        (matSub (matScale (qmul qtwo qone) (matId N) N N) (matScale c AE N N) N N) N N) N N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matSub,subst_matScale,subst_matId,subst_qhalf,subst_qtwo,subst_qone]
  exact unit_half_entry hi hj

private theorem unit_res_entry {c G Q Cub N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell
      (matScale (qmul qhalf qhalf)
        (matAdd (matScale (qmul qfour (qmul qone qone)) G N N)
          (matScale (qmul c c)
            (matSub (matScale c Cub N N) (matScale (qmul qthree qone) Q N N) N N) N N) N N) N N) i j ≐
      cell (matAdd G
        (matScale (qmul c c)
          (matSub (matScale (qmul (qmul qhalf qhalf) c) Cub N N)
            (matScale (qmul qthree (qmul qhalf qhalf)) Q N N) N N) N N) N N) i j := by
  have hL := (matScale_at (qmul qhalf qhalf)
      (matAdd (matScale (qmul qfour (qmul qone qone)) G N N)
        (matScale (qmul c c) (matSub (matScale c Cub N N) (matScale (qmul qthree qone) Q N N) N N)
          N N) N N) N N i j hi hj).eqTrans
    (qmul_congr (.eqRefl _) ((matAdd_at (matScale (qmul qfour (qmul qone qone)) G N N)
        (matScale (qmul c c) (matSub (matScale c Cub N N) (matScale (qmul qthree qone) Q N N) N N)
          N N) N N i j hi hj).eqTrans
      (qadd_congr (matScale_at (qmul qfour (qmul qone qone)) G N N i j hi hj)
        ((matScale_at (qmul c c)
            (matSub (matScale c Cub N N) (matScale (qmul qthree qone) Q N N) N N) N N i j hi hj).eqTrans
          (qmul_congr (.eqRefl _) ((matSub_at (matScale c Cub N N)
              (matScale (qmul qthree qone) Q N N) N N i j hi hj).eqTrans
            (qsub_congr (matScale_at c Cub N N i j hi hj) (matScale_at (qmul qthree qone) Q N N i j hi hj))))))))
  have hR := (matAdd_at G (matScale (qmul c c)
      (matSub (matScale (qmul (qmul qhalf qhalf) c) Cub N N)
        (matScale (qmul qthree (qmul qhalf qhalf)) Q N N) N N) N N) N N i j hi hj).eqTrans
    (qadd_congr (.eqRefl _)
      ((matScale_at (qmul c c) (matSub (matScale (qmul (qmul qhalf qhalf) c) Cub N N)
          (matScale (qmul qthree (qmul qhalf qhalf)) Q N N) N N) N N i j hi hj).eqTrans
        (qmul_congr (.eqRefl _) ((matSub_at (matScale (qmul (qmul qhalf qhalf) c) Cub N N)
            (matScale (qmul qthree (qmul qhalf qhalf)) Q N N) N N i j hi hj).eqTrans
          (qsub_congr (matScale_at (qmul (qmul qhalf qhalf) c) Cub N N i j hi hj)
            (matScale_at (qmul qthree (qmul qhalf qhalf)) Q N N i j hi hj))))))
  exact hL.eqTrans ((scalar_unit_res c (cell G i j) (cell Q i j) (cell Cub i j)).eqTrans hR.eqSymm)

private theorem unit_res_simplify (c G Q Cub N : PTm n) :
    Γ ⊢[PRAAx] same
      (matScale (qmul qhalf qhalf)
        (matAdd (matScale (qmul qfour (qmul qone qone)) G N N)
          (matScale (qmul c c)
            (matSub (matScale c Cub N N) (matScale (qmul qthree qone) Q N N) N N) N N) N N) N N)
      (matAdd G
        (matScale (qmul c c)
          (matSub (matScale (qmul (qmul qhalf qhalf) c) Cub N N)
            (matScale (qmul qthree (qmul qhalf qhalf)) Q N N) N N) N N) N N) N N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matScale,subst_matAdd,subst_matSub,subst_qone,subst_qthree,subst_qfour,subst_qhalf]
  exact unit_res_entry hi hj

/-! ## Cleared-Denominator Variable-Rank Hermitian Newton Step -/

theorem coded_hermitian_newton_step {G G' F E A d c N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hd : Γ ⊢[PRAAx] point d ≐ d)
    (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale d (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale d (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N) (matAdd G (matScale c E N N) N N) N N) :
    Γ ⊢[PRAAx] same (pull G' (correct A E F d c N) N)
      (matAdd (matScale (qmul qfour (qmul d d)) G N N)
        (matScale (qmul c c) (nextDefect A E d c N) N N) N N) N N := by
  let B0 := matScale (qmul qtwo d) (matId N) N N
  let AE := rightMap A E N N N
  let EA := rightMap E A N N N
  let C1 := matScale c AE N N
  let C2 := matScale c EA N N
  let K := matSub B0 C1 N N
  let Kstar := matSub B0 C2 N N
  let GcE := matAdd G (matScale c E N N) N N
  let Q := quad A E N
  let Cub := cubic A E N
  have h2d : Γ ⊢[PRAAx] point (qmul qtwo d) ≐ qmul qtwo d :=
    (point_mul qtwo d).eqTrans (qmul_congr point_qtwo hd)
  have hAdjK : Γ ⊢[PRAAx] same (adjoint K N N) Kstar N N := by
    have ha := adjoint_sub (Γ := Γ) B0 C1 N N
    have hb0 := self_adjoint_scale h2d (adjoint_id N)
    have hc1 := chain (adjoint_scale c AE N N) (matScale_congr hc
      (chain (reverse_product A E N N N) (chain (post (adjoint A N N) N hE) (pre E N hA))))
    exact chain ha (matSub_congr hb0 hc1)
  have hPull1 : Γ ⊢[PRAAx] same (pull G' (correct A E F d c N) N) (pull GcE K N) N N :=
    chain (compose G' F K N) (pull_congr hF (same_refl K N N))
  -- Simplify (G + cE) K to R = 2d G + (dc E - c² Q)
  let R0 := matSub (matScale (qmul qtwo d) GcE N N)
    (matAdd (matScale c (matScale d E N N) N N) (matScale c (matScale c Q N N) N N) N N) N N
  let R := matAdd (matScale (qmul qtwo d) G N N)
    (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N
  have hRight0 : Γ ⊢[PRAAx] same (rightMap GcE K N N N) R0 N N := by
    have hr0 := rightMap_sub_right (Γ := Γ) GcE B0 C1 N N N
    have hr1 := chain (rightMap_scale_right (Γ := Γ) (qmul qtwo d) GcE (matId N) N N N)
      (matScale_congr (.eqRefl _) (rightMap_id_right GcE N N (matAdd_canonical _ _ _ _)))
    have hr2a := rightMap_add_left (Γ := Γ) G (matScale c E N N) C1 N N N
    have hGC1 : Γ ⊢[PRAAx] same (rightMap G C1 N N N) (matScale c (matScale d E N N) N N) N N := by
      have p1 := rightMap_scale_right (Γ := Γ) c G AE N N N
      have p2 : Γ ⊢[PRAAx] same (rightMap G AE N N N) (matScale d E N N) N N :=
        chain (flip (assoc G A E N N N N)) (chain (post E N hGA)
          (chain (rightMap_scale_left d (matId N) E N N N)
            (matScale_congr (.eqRefl d) (rightMap_id_left E N N (canonical_of_self_adjoint hE)))))
      exact chain p1 (matScale_congr (.eqRefl c) p2)
    have hCE1 : Γ ⊢[PRAAx] same (rightMap (matScale c E N N) C1 N N N)
        (matScale c (matScale c Q N N) N N) N N :=
      chain (rightMap_scale_left c E C1 N N N) (matScale_congr (.eqRefl c)
        (rightMap_scale_right c E AE N N N))
    exact chain hr0 (matSub_congr hr1 (chain hr2a (matAdd_congr hGC1 hCE1)))
  have hRight := chain hRight0 (step_right_simplify d c G E Q N)
  -- Simplify (EA) R to S = 2d (d E) + (dc Q - c² Cub)
  let S := matAdd (matScale (qmul qtwo d) (matScale d E N N) N N)
    (matSub (matScale (qmul d c) Q N N) (matScale (qmul c c) Cub N N) N N) N N
  have hEA_R : Γ ⊢[PRAAx] same (rightMap EA R N N N) S N N := by
    have s0 := rightMap_add_right (Γ := Γ) EA (matScale (qmul qtwo d) G N N)
      (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N N
    have s1 := chain (rightMap_scale_right (Γ := Γ) (qmul qtwo d) EA G N N N)
      (matScale_congr (.eqRefl _) (mul_EA_G hE hAG))
    have s2 := rightMap_sub_right (Γ := Γ) EA (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N N
    have s2a := chain (rightMap_scale_right (Γ := Γ) (qmul d c) EA E N N N)
      (matScale_congr (.eqRefl _) (mul_EA_E A E N))
    have s2b := chain (rightMap_scale_right (Γ := Γ) (qmul c c) EA Q N N N)
      (matScale_congr (.eqRefl _) (mul_EA_quad A E N))
    exact chain s0 (matAdd_congr s1 (chain s2 (matSub_congr s2a s2b)))
  -- Combine Kstar * R = 2d R - c S
  let L := matSub (matScale (qmul qtwo d) R N N) (matScale c S N N) N N
  have hLeft : Γ ⊢[PRAAx] same (pull GcE K N) L N N := by
    have p1 := chain (post (rightMap GcE K N N N) N hAdjK) (pre Kstar N hRight)
    have p2 := rightMap_sub_left (Γ := Γ) B0 C2 R N N N
    have p2a := chain (rightMap_scale_left (Γ := Γ) (qmul qtwo d) (matId N) R N N N)
      (matScale_congr (.eqRefl _) (rightMap_id_left R N N (matAdd_canonical _ _ _ _)))
    have p2b := chain (rightMap_scale_left (Γ := Γ) c EA R N N N) (matScale_congr (.eqRefl c) hEA_R)
    exact chain p1 (chain p2 (matSub_congr p2a p2b))
  exact chain hPull1 (chain hLeft (step_final_simplify d c G E Q Cub N))

/-! ## Unit-Scale Exact-Inverse Hermitian Newton Step -/

private theorem unitCorrect_same (A E F c N : PTm n) :
    Γ ⊢[PRAAx] same (unitCorrect A E F c N) (matScale qhalf (correct A E F qone c N) N N) N N :=
  chain (pre F N (unit_half_simplify c (rightMap A E N N N) N))
    (rightMap_scale_right (Γ := Γ) qhalf F
      (matSub (matScale (qmul qtwo qone) (matId N) N N)
        (matScale c (rightMap A E N N N) N N) N N) N N N)

theorem coded_hermitian_newton_unit_step {G G' F E A c N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matId N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matId N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N) (matAdd G (matScale c E N N) N N) N N) :
    Γ ⊢[PRAAx] same (pull G' (unitCorrect A E F c N) N)
      (matAdd G (matScale (qmul c c) (unitNextDefect A E c N) N N) N N) N N := by
  have hPullU : Γ ⊢[PRAAx] same (pull G' (unitCorrect A E F c N) N)
      (matScale (qmul qhalf qhalf) (pull G' (correct A E F qone c N) N) N N) N N := by
    refine chain (pull_congr (same_refl G' N N) (unitCorrect_same A E F c N)) ?_
    let H := correct A E F qone c N
    have hR := rightMap_scale_right (Γ := Γ) qhalf G' H N N N
    have hL := chain (adjoint_scale (Γ := Γ) qhalf H N N)
      (matScale_congr point_qhalf (same_refl (adjoint H N N) N N))
    exact chain (pre (adjoint (matScale qhalf H N N) N N) N hR)
      (chain (post (matScale qhalf (rightMap G' H N N N) N N) N hL)
        (chain (rightMap_scale_left qhalf (adjoint H N N) (matScale qhalf (rightMap G' H N N N) N N) N N N)
          (chain (matScale_congr (.eqRefl _) (rightMap_scale_right qhalf (adjoint H N N) (rightMap G' H N N N) N N N))
            (matScale_mul qhalf qhalf (pull G' H N) N N))))
  have hMain := coded_hermitian_newton_step hE hA point_one hc
    (chain hAG (flip (matScale_one (matId N) N N (matId_canonical N))))
    (chain hGA (flip (matScale_one (matId N) N N (matId_canonical N)))) hF
  exact chain hPullU
    (chain (matScale_congr (.eqRefl _) hMain) (unit_res_simplify c G (quad A E N) (cubic A E N) N))

#print axioms nextDefect_self_adjoint
#print axioms unitNextDefect_self_adjoint
#print axioms coded_hermitian_newton_step
#print axioms coded_hermitian_newton_unit_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHermitianNewton
