import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedHermitianNewton

/-! Division-by-2-free, adjugate-scaled variable-rank Hermitian Hensel lifting
for coded Gaussian rational tables of arbitrary rank `N : PTm n`:
  1. One-step identity (`coded_hensel_step`): if `F* G' F = G + (4 δ c) E`
     with `A, E` self-adjoint, `δ, c` real, and `A G = G A = δ I`, then
     `henselCorrect A E F c N = F (I - 2 c A E)` satisfies
     `F₁* G' F₁ = G + (4 δ c²) henselNextDefect A E c N`, preserving `G`
     with zero divisions by `2` or `δ` (`p = 2` compatible).
  2. Iterated lifting (`coded_hensel_iterate`): packs `(F_k, E_k, c_k)` via
     `rec2` and proves quadratic convergence `F_k* G' F_k = G + 4 δ c^(2^k) E_k`
     with `E_k* = E_k` for every internal step `k : PTm n` by QF induction. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHenselLift

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFieldTactics (eq_of_reps_same qmul_represents_one_left)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalConjugation
  (point point_add point_mul point_one point_congr point_canonical subst_point)
open GaussianRationalHorner
  (qadd qmul canonical canonical_congr canonical_unique qadd_canonical qmul_canonical
   qadd_represents qmul_represents represents represents_congr positive_product
   subst_qadd subst_qmul)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qsub qsub_canonical qsub_represents)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle power_one power_add)
open GaussianRationalReciprocal (power powerF subst_power)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr rescale_to subst_qone)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRootAlgebra (equal_of_values re_add im_add re_sub im_sub re_mul im_mul re_one im_one)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId matAdd_at matSub_at matScale_at matAdd_congr matSub_congr
   matScale_congr matAdd_canonical matSub_canonical matId_canonical canonical_of_self_adjoint
   rightMap_add_left rightMap_add_right rightMap_sub_left rightMap_sub_right
   rightMap_scale_left rightMap_scale_right rightMap_id_left rightMap_id_right
   sameBit subst_sameBit same_of_sameBit sameBit_of_same same_refl
   adjoint_id adjoint_sub adjoint_scale self_adjoint_sub self_adjoint_scale
   subst_matAdd subst_matSub subst_matScale subst_matId)
open SpreadCodedHermitianNewton
  (qtwo qthree qfour subst_qtwo subst_qthree subst_qfour point_qtwo point_qthree
   quad cubic subst_quad subst_cubic quad_self_adjoint cubic_self_adjoint pull_congr)
open SpreadMatrixTrace (same row flip chain pre post assoc star reverse_product subst_same)
open SpreadNeighborTraceForm (pull compose subst_pull)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Division-Free Hensel Operators -/

theorem point_qfour : Γ ⊢[PRAAx] point (qfour : PTm n) ≐ qfour :=
  (point_add qtwo qtwo).eqTrans (qadd_congr point_qtwo point_qtwo)

def henselCorrect (A E F c N : PTm n) : PTm n :=
  rightMap F (matSub (matId N) (matScale (qmul qtwo c) (rightMap A E N N N) N N) N N) N N N

def henselNextDefect (A E c N : PTm n) : PTm n :=
  matSub (matScale (qmul qfour c) (cubic A E N) N N)
    (matScale qthree (quad A E N) N N) N N

ipra_subst henselCorrect
ipra_subst henselNextDefect

theorem henselNextDefect_self_adjoint {A E c N : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hc : Γ ⊢[PRAAx] point c ≐ c) :
    Γ ⊢[PRAAx] same (adjoint (henselNextDefect A E c N) N N) (henselNextDefect A E c N) N N :=
  self_adjoint_sub
    (self_adjoint_scale ((point_mul qfour c).eqTrans (qmul_congr point_qfour hc))
      (cubic_self_adjoint hA hE))
    (self_adjoint_scale point_qthree (quad_self_adjoint hA hE))

/-! ## Compact Scalar Algebra Building Blocks -/

private theorem qone_rep :
    Γ ⊢[PRAAx] represents (qone : PTm n) ComplexLogarithmRemainder.oneCode one :=
  GaussianRationalHorner.ofGaussian_represents _ _ (le_refl one)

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

private theorem qmul_sub (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qsub b c) ≐ qsub (qmul a b) (qmul a c) := by
  let E := rawDen a * rawDen b * rawDen c
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _
    (positive_product _ _ (raw_den_positive a) (raw_den_positive b)) (raw_den_positive c)
  have ha := rescale_to a (rawGaussian a) (rawDen a) (rawDen b * rawDen c) E
    (raw_represents (Γ := Γ) a) (by unfold E; ipra_ring)
  have hb := rescale_to b (rawGaussian b) (rawDen b) (rawDen a * rawDen c) E
    (raw_represents (Γ := Γ) b) (by unfold E; ipra_ring)
  have hc := rescale_to c (rawGaussian c) (rawDen c) (rawDen a * rawDen b) E
    (raw_represents (Γ := Γ) c) (by unfold E; ipra_ring)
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

private theorem lin_step1 (a x y : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd a (qadd x x)) (qadd x y) ≐ qadd a (qsub x y) := by
  let E := rawDen a * rawDen x * rawDen y
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _
    (positive_product _ _ (raw_den_positive a) (raw_den_positive x)) (raw_den_positive y)
  have ha := rescale_to a (rawGaussian a) (rawDen a) (rawDen x * rawDen y) E
    (raw_represents (Γ := Γ) a) (by unfold E; ipra_ring)
  have hx := rescale_to x (rawGaussian x) (rawDen x) (rawDen a * rawDen y) E
    (raw_represents (Γ := Γ) x) (by unfold E; ipra_ring)
  have hy := rescale_to y (rawGaussian y) (rawDen y) (rawDen a * rawDen x) E
    (raw_represents (Γ := Γ) y) (by unfold E; ipra_ring)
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

private theorem two_mul_factor (δ c t : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul qtwo c) (qmul δ t) ≐ qmul (qmul (qmul qtwo δ) c) t := by
  have hcδ : Γ ⊢[PRAAx] qmul (qmul qtwo c) δ ≐ qmul (qmul qtwo δ) c :=
    (qmul_associative qtwo c δ).eqTrans
      ((qmul_congr (.eqRefl qtwo) (qmul_commutative c δ)).eqTrans
        (qmul_associative qtwo δ c).eqSymm)
  exact (qmul_associative (qmul qtwo c) δ t).eqSymm.eqTrans (qmul_congr hcδ (.eqRefl t))

private theorem hensel_scalar_right (δ c g e q : PTm n) :
    Γ ⊢[PRAAx]
      qsub (qadd g (qmul (qmul (qmul qfour δ) c) e))
        (qadd (qmul (qmul qtwo c) (qmul δ e))
          (qmul (qmul qtwo c) (qmul (qmul (qmul qfour δ) c) q))) ≐
      qadd g (qsub (qmul (qmul (qmul qtwo δ) c) e)
        (qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) q)) := by
  let x := qmul (qmul (qmul qtwo δ) c) e
  let y := qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) q
  have h4eq : Γ ⊢[PRAAx] qmul (qmul qfour δ) c ≐ qmul qtwo (qmul (qmul qtwo δ) c) :=
    (qmul_congr (qmul_congr qmul_qtwo_qtwo.eqSymm (.eqRefl δ)) (.eqRefl c)).eqTrans
      ((qmul_congr (qmul_associative qtwo qtwo δ) (.eqRefl c)).eqTrans
        (qmul_associative qtwo (qmul qtwo δ) c))
  have he4 : Γ ⊢[PRAAx] qmul (qmul (qmul qfour δ) c) e ≐ qadd x x :=
    (qmul_congr h4eq (.eqRefl e)).eqTrans
      ((qmul_associative qtwo (qmul (qmul qtwo δ) c) e).eqTrans (qmul_qtwo_left x))
  have hq2 : Γ ⊢[PRAAx] qmul (qmul qtwo c) (qmul (qmul (qmul qfour δ) c) q) ≐ y :=
    (qmul_associative (qmul qtwo c) (qmul (qmul qfour δ) c) q).eqSymm.eqTrans
      (qmul_congr (qmul_shuffle qtwo c (qmul qfour δ) c) (.eqRefl q))
  have hL := qsub_congr (qadd_congr (.eqRefl g) he4) (qadd_congr (two_mul_factor δ c e) hq2)
  exact hL.eqTrans (lin_step1 g x y)

private theorem hensel_scalar_final (δ c g e q cub : PTm n) :
    Γ ⊢[PRAAx]
      qsub
        (qadd g (qsub (qmul (qmul (qmul qtwo δ) c) e)
          (qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) q)))
        (qmul (qmul qtwo c)
          (qadd (qmul δ e) (qsub (qmul (qmul (qmul qtwo δ) c) q)
            (qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) cub)))) ≐
      qadd g (qmul (qmul (qmul qfour δ) (qmul c c))
        (qsub (qmul (qmul qfour c) cub) (qmul qthree q))) := by
  let e' := qmul (qmul (qmul qtwo δ) c) e
  let q' := qmul (qmul (qmul qfour δ) (qmul c c)) q
  let cub' := qmul (qmul (qmul qfour δ) (qmul c c)) (qmul (qmul qfour c) cub)
  have hq2L : Γ ⊢[PRAAx] qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) q ≐ qadd q' q' :=
    ((qmul_congr (qmul_associative qtwo (qmul qfour δ) (qmul c c)) (.eqRefl q)).eqTrans
      (qmul_associative qtwo (qmul (qmul qfour δ) (qmul c c)) q)).eqTrans (qmul_qtwo_left q')
  have h2cq : Γ ⊢[PRAAx] qmul (qmul qtwo c) (qmul (qmul (qmul qtwo δ) c) q) ≐ q' := by
    have hcoeff : Γ ⊢[PRAAx] qmul (qmul qtwo c) (qmul (qmul qtwo δ) c) ≐
        qmul (qmul qfour δ) (qmul c c) :=
      (qmul_shuffle qtwo c (qmul qtwo δ) c).eqTrans
        (qmul_congr ((qmul_associative qtwo qtwo δ).eqSymm.eqTrans
          (qmul_congr qmul_qtwo_qtwo (.eqRefl δ))) (.eqRefl (qmul c c)))
    exact (qmul_associative (qmul qtwo c) (qmul (qmul qtwo δ) c) q).eqSymm.eqTrans
      (qmul_congr hcoeff (.eqRefl q))
  have h2ccub : Γ ⊢[PRAAx]
      qmul (qmul qtwo c) (qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) cub) ≐ cub' := by
    have h1 : Γ ⊢[PRAAx]
        qmul (qmul qtwo c) (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) ≐
        qmul (qmul qfour (qmul qfour δ)) (qmul c (qmul c c)) :=
      (qmul_shuffle qtwo c (qmul qtwo (qmul qfour δ)) (qmul c c)).eqTrans
        (qmul_congr ((qmul_associative qtwo qtwo (qmul qfour δ)).eqSymm.eqTrans
          (qmul_congr qmul_qtwo_qtwo (.eqRefl _))) (.eqRefl _))
    have h2 : Γ ⊢[PRAAx]
        qmul (qmul (qmul qfour δ) (qmul c c)) (qmul qfour c) ≐
        qmul (qmul qfour (qmul qfour δ)) (qmul c (qmul c c)) :=
      (qmul_shuffle (qmul qfour δ) (qmul c c) qfour c).eqTrans
        (qmul_congr (qmul_commutative (qmul qfour δ) qfour) (qmul_commutative (qmul c c) c))
    exact ((qmul_associative _ _ cub).eqSymm.eqTrans (qmul_congr (h1.eqTrans h2.eqSymm) (.eqRefl cub))).eqTrans
      (qmul_associative (qmul (qmul qfour δ) (qmul c c)) (qmul qfour c) cub)
  have hsub2 : Γ ⊢[PRAAx]
      qmul (qmul qtwo c)
        (qadd (qmul δ e) (qsub (qmul (qmul (qmul qtwo δ) c) q)
          (qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) cub))) ≐
      qadd e' (qsub q' cub') :=
    (qmul_add (qmul qtwo c) (qmul δ e) _).eqTrans
      (qadd_congr (two_mul_factor δ c e) ((qmul_sub (qmul qtwo c) _ _).eqTrans (qsub_congr h2cq h2ccub)))
  have hL : Γ ⊢[PRAAx]
      qsub (qadd g (qsub e' (qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) q)))
        (qmul (qmul qtwo c)
          (qadd (qmul δ e) (qsub (qmul (qmul (qmul qtwo δ) c) q)
            (qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) cub)))) ≐
      qadd g (qsub cub' (qadd (qadd q' q') q')) :=
    (qsub_congr (qadd_congr (.eqRefl g) (qsub_congr (.eqRefl e') hq2L)) hsub2).eqTrans
      (lin_step2 g e' q' cub')
  have hq3 : Γ ⊢[PRAAx] qmul (qmul (qmul qfour δ) (qmul c c)) (qmul qthree q) ≐ qadd (qadd q' q') q' :=
    ((qmul_associative _ qthree q).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ qthree) (.eqRefl q)).eqTrans
        (qmul_associative qthree _ q))).eqTrans (qmul_qthree_left q')
  have hR : Γ ⊢[PRAAx]
      qadd g (qmul (qmul (qmul qfour δ) (qmul c c))
        (qsub (qmul (qmul qfour c) cub) (qmul qthree q))) ≐
      qadd g (qsub cub' (qadd (qadd q' q') q')) :=
    qadd_congr (.eqRefl g) ((qmul_sub _ _ _).eqTrans (qsub_congr (.eqRefl cub') hq3))
  exact hL.eqTrans hR.eqSymm

/-! ## Matrix Transport Helpers -/

private theorem mul_EA_G {G A E δ N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (rightMap (rightMap E A N N N) G N N N) (matScale δ E N N) N N := by
  have h1 := assoc (Γ := Γ) E A G N N N N
  have h2 := pre (Γ := Γ) E N hAG
  have h3 := rightMap_scale_right (Γ := Γ) δ E (matId N) N N N
  have h4 := matScale_congr (.eqRefl δ) (rightMap_id_right E N N (canonical_of_self_adjoint hE))
  exact chain h1 (chain h2 (chain h3 h4))

private theorem mul_EA_E (A E N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (rightMap E A N N N) E N N N) (quad A E N) N N :=
  assoc E A E N N N N

private theorem mul_EA_quad (A E N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (rightMap E A N N N) (quad A E N) N N N) (cubic A E N) N N :=
  assoc E A (quad A E N) N N N N

private theorem hensel_right_entry {δ c G E Q N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell
      (matSub (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N)
        (matAdd (matScale (qmul qtwo c) (matScale δ E N N) N N)
          (matScale (qmul qtwo c) (matScale (qmul (qmul qfour δ) c) Q N N) N N) N N) N N) i j ≐
      cell
        (matAdd G (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
          (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N) i j := by
  have hL1 := (matAdd_at G (matScale (qmul (qmul qfour δ) c) E N N) N N i j hi hj).eqTrans
    (qadd_congr (.eqRefl _) (matScale_at (qmul (qmul qfour δ) c) E N N i j hi hj))
  have hL2 := (matAdd_at (matScale (qmul qtwo c) (matScale δ E N N) N N)
      (matScale (qmul qtwo c) (matScale (qmul (qmul qfour δ) c) Q N N) N N) N N i j hi hj).eqTrans
    (qadd_congr
      ((matScale_at (qmul qtwo c) (matScale δ E N N) N N i j hi hj).eqTrans
        (qmul_congr (.eqRefl _) (matScale_at δ E N N i j hi hj)))
      ((matScale_at (qmul qtwo c) (matScale (qmul (qmul qfour δ) c) Q N N) N N i j hi hj).eqTrans
        (qmul_congr (.eqRefl _) (matScale_at (qmul (qmul qfour δ) c) Q N N i j hi hj))))
  have hL := (matSub_at _ _ N N i j hi hj).eqTrans (qsub_congr hL1 hL2)
  have hR := (matAdd_at G (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
      (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N i j hi hj).eqTrans
    (qadd_congr (.eqRefl _)
      ((matSub_at (matScale (qmul (qmul qtwo δ) c) E N N)
          (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N i j hi hj).eqTrans
        (qsub_congr (matScale_at (qmul (qmul qtwo δ) c) E N N i j hi hj)
          (matScale_at (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N i j hi hj))))
  exact hL.eqTrans
    ((hensel_scalar_right δ c (cell G i j) (cell E i j) (cell Q i j)).eqTrans hR.eqSymm)

private theorem hensel_right_simplify (δ c G E Q N : PTm n) :
    Γ ⊢[PRAAx] same
      (matSub (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N)
        (matAdd (matScale (qmul qtwo c) (matScale δ E N N) N N)
          (matScale (qmul qtwo c) (matScale (qmul (qmul qfour δ) c) Q N N) N N) N N) N N)
      (matAdd G (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
        (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N) N N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_matSub, subst_matAdd, subst_matScale, subst_qtwo, subst_qfour]
  exact hensel_right_entry hi hj

private theorem hensel_final_entry {δ c G E Q Cub N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell
      (matSub
        (matAdd G (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
          (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N)
        (matScale (qmul qtwo c)
          (matAdd (matScale δ E N N)
            (matSub (matScale (qmul (qmul qtwo δ) c) Q N N)
              (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Cub N N) N N) N N) N N)
        N N) i j ≐
      cell (matAdd G
        (matScale (qmul (qmul qfour δ) (qmul c c))
          (matSub (matScale (qmul qfour c) Cub N N) (matScale qthree Q N N) N N) N N) N N) i j := by
  have hL1 := (matAdd_at G (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
      (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N i j hi hj).eqTrans
    (qadd_congr (.eqRefl _)
      ((matSub_at (matScale (qmul (qmul qtwo δ) c) E N N)
          (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N i j hi hj).eqTrans
        (qsub_congr (matScale_at (qmul (qmul qtwo δ) c) E N N i j hi hj)
          (matScale_at (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N i j hi hj))))
  have hL2 := (matScale_at (qmul qtwo c)
      (matAdd (matScale δ E N N)
        (matSub (matScale (qmul (qmul qtwo δ) c) Q N N)
          (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Cub N N) N N) N N) N N i j hi hj).eqTrans
    (qmul_congr (.eqRefl _)
      ((matAdd_at (matScale δ E N N)
          (matSub (matScale (qmul (qmul qtwo δ) c) Q N N)
            (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Cub N N) N N) N N i j hi hj).eqTrans
        (qadd_congr (matScale_at δ E N N i j hi hj)
          ((matSub_at (matScale (qmul (qmul qtwo δ) c) Q N N)
              (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Cub N N) N N i j hi hj).eqTrans
            (qsub_congr (matScale_at (qmul (qmul qtwo δ) c) Q N N i j hi hj)
              (matScale_at (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Cub N N i j hi hj))))))
  have hL := (matSub_at _ _ N N i j hi hj).eqTrans (qsub_congr hL1 hL2)
  have hR := (matAdd_at G
      (matScale (qmul (qmul qfour δ) (qmul c c))
        (matSub (matScale (qmul qfour c) Cub N N) (matScale qthree Q N N) N N) N N) N N i j hi hj).eqTrans
    (qadd_congr (.eqRefl _)
      ((matScale_at (qmul (qmul qfour δ) (qmul c c))
          (matSub (matScale (qmul qfour c) Cub N N) (matScale qthree Q N N) N N) N N i j hi hj).eqTrans
        (qmul_congr (.eqRefl _)
          ((matSub_at (matScale (qmul qfour c) Cub N N) (matScale qthree Q N N) N N i j hi hj).eqTrans
            (qsub_congr (matScale_at (qmul qfour c) Cub N N i j hi hj)
              (matScale_at qthree Q N N i j hi hj))))))
  exact hL.eqTrans
    ((hensel_scalar_final δ c (cell G i j) (cell E i j) (cell Q i j) (cell Cub i j)).eqTrans
      hR.eqSymm)

private theorem hensel_final_simplify (δ c G E Q Cub N : PTm n) :
    Γ ⊢[PRAAx] same
      (matSub
        (matAdd G (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
          (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N)
        (matScale (qmul qtwo c)
          (matAdd (matScale δ E N N)
            (matSub (matScale (qmul (qmul qtwo δ) c) Q N N)
              (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Cub N N) N N) N N) N N)
        N N)
      (matAdd G
        (matScale (qmul (qmul qfour δ) (qmul c c))
          (matSub (matScale (qmul qfour c) Cub N N) (matScale qthree Q N N) N N) N N) N N) N N := by
  unfold same row
  ipra_enter [hi, hj] using
    [subst_matSub, subst_matAdd, subst_matScale, subst_qtwo, subst_qthree, subst_qfour]
  exact hensel_final_entry hi hj

/-! ## Division-Free One-Step Hensel Identity -/

theorem coded_hensel_step {G G' F E A δ c N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (_hδ : Γ ⊢[PRAAx] point δ ≐ δ)
    (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N) :
    Γ ⊢[PRAAx] same (pull G' (henselCorrect A E F c N) N)
      (matAdd G
        (matScale (qmul (qmul qfour δ) (qmul c c)) (henselNextDefect A E c N) N N) N N) N N := by
  let AE := rightMap A E N N N
  let EA := rightMap E A N N N
  let K := matSub (matId N) (matScale (qmul qtwo c) AE N N) N N
  let Kstar := matSub (matId N) (matScale (qmul qtwo c) EA N N) N N
  let M := matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N
  let Q := quad A E N
  let Cub := cubic A E N
  have h2c : Γ ⊢[PRAAx] point (qmul qtwo c) ≐ qmul qtwo c :=
    (point_mul qtwo c).eqTrans (qmul_congr point_qtwo hc)
  have hAdjK : Γ ⊢[PRAAx] same (adjoint K N N) Kstar N N := by
    have ha := adjoint_sub (Γ := Γ) (matId N) (matScale (qmul qtwo c) AE N N) N N
    have hc1 := chain (adjoint_scale (Γ := Γ) (qmul qtwo c) AE N N) (matScale_congr h2c
      (chain (reverse_product A E N N N) (chain (post (adjoint A N N) N hE) (pre E N hA))))
    exact chain ha (matSub_congr (adjoint_id N) hc1)
  have hPull1 : Γ ⊢[PRAAx] same (pull G' (henselCorrect A E F c N) N) (pull M K N) N N :=
    chain (compose G' F K N) (pull_congr hF (same_refl K N N))
  let R0 := matSub M
    (matAdd (matScale (qmul qtwo c) (matScale δ E N N) N N)
      (matScale (qmul qtwo c) (matScale (qmul (qmul qfour δ) c) Q N N) N N) N N) N N
  let R := matAdd G (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
    (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N
  have hRight0 : Γ ⊢[PRAAx] same (rightMap M K N N N) R0 N N := by
    have hr0 := rightMap_sub_right (Γ := Γ) M (matId N) (matScale (qmul qtwo c) AE N N) N N N
    have hr1 : Γ ⊢[PRAAx] same (rightMap M (matId N) N N N) M N N :=
      rightMap_id_right M N N (matAdd_canonical (Γ := Γ) G (matScale (qmul (qmul qfour δ) c) E N N) N N)
    have hr2a := rightMap_add_left (Γ := Γ) G (matScale (qmul (qmul qfour δ) c) E N N)
      (matScale (qmul qtwo c) AE N N) N N N
    have hGC1 : Γ ⊢[PRAAx]
        same (rightMap G (matScale (qmul qtwo c) AE N N) N N N)
          (matScale (qmul qtwo c) (matScale δ E N N) N N) N N := by
      have p1 := rightMap_scale_right (Γ := Γ) (qmul qtwo c) G AE N N N
      have p2 : Γ ⊢[PRAAx] same (rightMap G AE N N N) (matScale δ E N N) N N :=
        chain (flip (assoc G A E N N N N)) (chain (post E N hGA)
          (chain (rightMap_scale_left δ (matId N) E N N N)
            (matScale_congr (.eqRefl δ) (rightMap_id_left E N N (canonical_of_self_adjoint hE)))))
      exact chain p1 (matScale_congr (.eqRefl (qmul qtwo c)) p2)
    have hCE1 : Γ ⊢[PRAAx]
        same (rightMap (matScale (qmul (qmul qfour δ) c) E N N) (matScale (qmul qtwo c) AE N N) N N N)
          (matScale (qmul qtwo c) (matScale (qmul (qmul qfour δ) c) Q N N) N N) N N :=
      chain (rightMap_scale_right (qmul qtwo c) (matScale (qmul (qmul qfour δ) c) E N N) AE N N N)
        (matScale_congr (.eqRefl (qmul qtwo c))
          (rightMap_scale_left (qmul (qmul qfour δ) c) E AE N N N))
    exact chain hr0 (matSub_congr hr1 (chain hr2a (matAdd_congr hGC1 hCE1)))
  have hRight : Γ ⊢[PRAAx] same (rightMap M K N N N) R N N :=
    chain hRight0 (hensel_right_simplify δ c G E Q N)
  let S := matAdd (matScale δ E N N)
    (matSub (matScale (qmul (qmul qtwo δ) c) Q N N)
      (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Cub N N) N N) N N
  have hEA_R : Γ ⊢[PRAAx] same (rightMap EA R N N N) S N N := by
    have s0 := rightMap_add_right (Γ := Γ) EA G
      (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
        (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N N
    have s1 := mul_EA_G hE hAG
    have s2 := rightMap_sub_right (Γ := Γ) EA (matScale (qmul (qmul qtwo δ) c) E N N)
      (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N N
    have s2a := chain (rightMap_scale_right (Γ := Γ) (qmul (qmul qtwo δ) c) EA E N N N)
      (matScale_congr (.eqRefl _) (mul_EA_E A E N))
    have s2b := chain
      (rightMap_scale_right (Γ := Γ) (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) EA Q N N N)
      (matScale_congr (.eqRefl _) (mul_EA_quad A E N))
    exact chain s0 (matAdd_congr s1 (chain s2 (matSub_congr s2a s2b)))
  let L := matSub R (matScale (qmul qtwo c) S N N) N N
  have hLeft : Γ ⊢[PRAAx] same (pull M K N) L N N := by
    have p1 := chain (post (rightMap M K N N N) N hAdjK) (pre Kstar N hRight)
    have p2 := rightMap_sub_left (Γ := Γ) (matId N) (matScale (qmul qtwo c) EA N N) R N N N
    have p2a : Γ ⊢[PRAAx] same (rightMap (matId N) R N N N) R N N :=
      rightMap_id_left R N N (matAdd_canonical (Γ := Γ) G
        (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
          (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N)
    have p2b := chain (rightMap_scale_left (Γ := Γ) (qmul qtwo c) EA R N N N)
      (matScale_congr (.eqRefl _) hEA_R)
    exact chain p1 (chain p2 (matSub_congr p2a p2b))
  exact chain hPull1 (chain hLeft (hensel_final_simplify δ c G E Q Cub N))

/-! ## Packed Iterated Hensel State (`rec2`) and Convergence -/

private def hParam (A F E c N : PTm n) : PTm n := pairT (pairT A N) (pairT F (pairT E c))
private def hpA (p : PTm n) : PTm n := fstT (fstT p)
private def hpN (p : PTm n) : PTm n := sndT (fstT p)
private def hsF (st : PTm n) : PTm n := fstT st
private def hsE (st : PTm n) : PTm n := fstT (sndT st)
private def hsC (st : PTm n) : PTm n := sndT (sndT st)

ipra_subst hParam
ipra_subst hpA
ipra_subst hpN
ipra_subst hsF
ipra_subst hsE
ipra_subst hsC

private def henselBase : PTm 1 := sndT (var 0)

private def henselStep : PTm 3 :=
  pairT (henselCorrect (hpA (var 2)) (hsE (var 1)) (hsF (var 1)) (hsC (var 1)) (hpN (var 2)))
    (pairT (henselNextDefect (hpA (var 2)) (hsE (var 1)) (hsC (var 1)) (hpN (var 2)))
      (qmul (hsC (var 1)) (hsC (var 1))))

def henselState (A F E c N k : PTm n) : PTm n :=
  ap2 (rec2 henselBase henselStep) k (hParam A F E c N)
def henselF (A F E c N k : PTm n) : PTm n := hsF (henselState A F E c N k)
def henselE (A F E c N k : PTm n) : PTm n := hsE (henselState A F E c N k)
def henselC (A F E c N k : PTm n) : PTm n := hsC (henselState A F E c N k)

ipra_subst henselState [subst_ap2]
ipra_subst henselF
ipra_subst henselE
ipra_subst henselC

private theorem hpA_param (A F E c N : PTm n) : Γ ⊢[PRAAx] hpA (hParam A F E c N) ≐ A :=
  (congrFst (fst_pair (pairT A N) (pairT F (pairT E c)))).eqTrans (fst_pair A N)

private theorem hpN_param (A F E c N : PTm n) : Γ ⊢[PRAAx] hpN (hParam A F E c N) ≐ N :=
  (congrSnd (fst_pair (pairT A N) (pairT F (pairT E c)))).eqTrans (snd_pair A N)

private theorem congrPair {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pairT a b ≐ pairT a' b' :=
  congrAdd (congrMul (congrAdd ha hb) (congrAdd ha hb)) ha

private theorem henselCorrect_congr_AN {A A' E F c N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] henselCorrect A E F c N ≐ henselCorrect A' E F c N' := by
  ipra_congr (henselCorrect (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hA, .eqRefl E, .eqRefl F, .eqRefl c, hN] using [subst_henselCorrect]

private theorem henselNextDefect_congr_AN {A A' E c N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] henselNextDefect A E c N ≐ henselNextDefect A' E c N' := by
  ipra_congr (henselNextDefect (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hA, .eqRefl E, .eqRefl c, hN] using [subst_henselNextDefect]

theorem henselState_zero (A F E c N : PTm n) :
    Γ ⊢[PRAAx] henselState A F E c N zero ≐ pairT F (pairT E c) := by
  refine (rec2_zero henselBase henselStep (hParam A F E c N)).eqTrans ?_
  simp only [henselBase, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  exact snd_pair (pairT A N) (pairT F (pairT E c))

theorem henselF_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] henselF A F E c N zero ≐ F :=
  (congrFst (henselState_zero A F E c N)).eqTrans (fst_pair F (pairT E c))

private theorem henselSnd_zero (A F E c N : PTm n) :
    Γ ⊢[PRAAx] sndT (henselState A F E c N zero) ≐ pairT E c :=
  (congrSnd (henselState_zero A F E c N)).eqTrans (snd_pair F (pairT E c))

theorem henselE_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] henselE A F E c N zero ≐ E :=
  (congrFst (henselSnd_zero A F E c N)).eqTrans (fst_pair E c)

theorem henselC_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] henselC A F E c N zero ≐ c :=
  (congrSnd (henselSnd_zero A F E c N)).eqTrans (snd_pair E c)

theorem henselState_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] henselState A F E c N (succ k) ≐
      pairT (henselCorrect A (henselE A F E c N k) (henselF A F E c N k) (henselC A F E c N k) N)
        (pairT (henselNextDefect A (henselE A F E c N k) (henselC A F E c N k) N)
          (qmul (henselC A F E c N k) (henselC A F E c N k))) := by
  refine (rec2_succ henselBase henselStep k (hParam A F E c N)).eqTrans ?_
  simp only [henselStep, subst_pairT, subst_henselCorrect, subst_henselNextDefect, subst_qmul,
    subst_hpA, subst_hpN, subst_hsF, subst_hsE, subst_hsC, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact congrPair (henselCorrect_congr_AN (hpA_param A F E c N) (hpN_param A F E c N))
    (congrPair (henselNextDefect_congr_AN (hpA_param A F E c N) (hpN_param A F E c N)) (.eqRefl _))

theorem henselF_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] henselF A F E c N (succ k) ≐
      henselCorrect A (henselE A F E c N k) (henselF A F E c N k) (henselC A F E c N k) N :=
  (congrFst (henselState_succ A F E c N k)).eqTrans
    (fst_pair (henselCorrect A (henselE A F E c N k) (henselF A F E c N k) (henselC A F E c N k) N)
      (pairT (henselNextDefect A (henselE A F E c N k) (henselC A F E c N k) N)
        (qmul (henselC A F E c N k) (henselC A F E c N k))))

private theorem henselSnd_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] sndT (henselState A F E c N (succ k)) ≐
      pairT (henselNextDefect A (henselE A F E c N k) (henselC A F E c N k) N)
        (qmul (henselC A F E c N k) (henselC A F E c N k)) :=
  (congrSnd (henselState_succ A F E c N k)).eqTrans
    (snd_pair (henselCorrect A (henselE A F E c N k) (henselF A F E c N k) (henselC A F E c N k) N)
      (pairT (henselNextDefect A (henselE A F E c N k) (henselC A F E c N k) N)
        (qmul (henselC A F E c N k) (henselC A F E c N k))))

theorem henselE_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] henselE A F E c N (succ k) ≐
      henselNextDefect A (henselE A F E c N k) (henselC A F E c N k) N :=
  (congrFst (henselSnd_succ A F E c N k)).eqTrans
    (fst_pair (henselNextDefect A (henselE A F E c N k) (henselC A F E c N k) N)
      (qmul (henselC A F E c N k) (henselC A F E c N k)))

theorem henselC_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] henselC A F E c N (succ k) ≐ qmul (henselC A F E c N k) (henselC A F E c N k) :=
  (congrSnd (henselSnd_succ A F E c N k)).eqTrans
    (snd_pair (henselNextDefect A (henselE A F E c N k) (henselC A F E c N k) N)
      (qmul (henselC A F E c N k) (henselC A F E c N k)))

/-! ## Quantifier-Free Invariant and Quadratic Convergence -/

private theorem same_of_eq {T T' M N : PTm n} (h : Γ ⊢[PRAAx] T ≐ T') :
    Γ ⊢[PRAAx] same T T' M N := by
  unfold same row
  ipra_enter [hi, hj] with [h]
  exact cell_congr h (.eqRefl _) (.eqRefl _)

private theorem adjoint_congr_self {E E' N : PTm n} (h : Γ ⊢[PRAAx] E ≐ E') :
    Γ ⊢[PRAAx] adjoint E N N ≐ adjoint E' N N := by
  ipra_congr (adjoint (var 0) (var 1) (var 2) : PTm 3) with [h, .eqRefl N, .eqRefl N]
    using [subst_adjoint]

def henselInv (G' A G F E δ c N k : PTm n) : Fm PTm n :=
  sameBit (pull G' (henselF A F E c N k) N)
    (matAdd G (matScale (qmul (qmul qfour δ) (henselC A F E c N k)) (henselE A F E c N k) N N) N N)
    N N ≐ one ⋏
  (sameBit (adjoint (henselE A F E c N k) N N) (henselE A F E c N k) N N ≐ one ⋏
    (point (henselC A F E c N k) ≐ henselC A F E c N k ⋏
      henselC A F E c N k ≐ power c (pw two k)))

ipra_subst henselInv [subst_sameBit, subst_pull, subst_matAdd, subst_matScale, subst_qmul,
  subst_qfour, subst_adjoint, subst_point, subst_power, subst_ap2, subst_henselF, subst_henselE,
  subst_henselC]

private theorem henselInv_QF (G' A G F E δ c N k : PTm n) :
    (henselInv G' A G F E δ c N k).QF := by
  unfold henselInv
  exact ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩

private theorem henselInv_zero {G' A G F E δ c N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N) :
    Γ ⊢[PRAAx] henselInv G' A G F E δ c N zero := by
  have hF0 : Γ ⊢[PRAAx] same (henselF A F E c N zero) F N N :=
    same_of_eq (henselF_zero A F E c N)
  have h1 : Γ ⊢[PRAAx]
      sameBit (pull G' (henselF A F E c N zero) N)
        (matAdd G
          (matScale (qmul (qmul qfour δ) (henselC A F E c N zero)) (henselE A F E c N zero) N N) N N)
        N N ≐ one :=
    sameBit_of_same
      (chain (pull_congr (same_refl G' N N) hF0)
        (chain hF (matAdd_congr (same_refl G N N)
          (matScale_congr (qmul_congr (.eqRefl (qmul qfour δ)) (henselC_zero A F E c N).eqSymm)
            (same_of_eq (henselE_zero A F E c N).eqSymm)))))
  have h2 : Γ ⊢[PRAAx]
      sameBit (adjoint (henselE A F E c N zero) N N) (henselE A F E c N zero) N N ≐ one :=
    sameBit_of_same
      (chain (same_of_eq (adjoint_congr_self (henselE_zero A F E c N)))
        (chain hE (same_of_eq (henselE_zero A F E c N).eqSymm)))
  have h3 : Γ ⊢[PRAAx] point (henselC A F E c N zero) ≐ henselC A F E c N zero :=
    (point_congr (henselC_zero A F E c N)).eqTrans (hc.eqTrans (henselC_zero A F E c N).eqSymm)
  have h4 : Γ ⊢[PRAAx] henselC A F E c N zero ≐ power c (pw two zero) :=
    (henselC_zero A F E c N).eqTrans
      ((power_one c (canonical_congr hc.eqSymm (point_canonical c))).eqSymm.eqTrans
        (congrAp2 powerF (pw_zero two).eqSymm (.eqRefl c)))
  exact .andI h1 (.andI h2 (.andI h3 h4))

private theorem henselInv_step {G' A G F E δ c N k : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hih : Γ ⊢[PRAAx] henselInv G' A G F E δ c N k) :
    Γ ⊢[PRAAx] henselInv G' A G F E δ c N (succ k) := by
  have hF_k := same_of_sameBit hih.andE₁
  have hE_k := same_of_sameBit hih.andE₂.andE₁
  have hpt_k := hih.andE₂.andE₂.andE₁
  have hpow_k := hih.andE₂.andE₂.andE₂
  have hstep := coded_hensel_step hE_k hA hδ hpt_k hAG hGA hF_k
  have h1 : Γ ⊢[PRAAx]
      sameBit (pull G' (henselF A F E c N (succ k)) N)
        (matAdd G
          (matScale (qmul (qmul qfour δ) (henselC A F E c N (succ k)))
            (henselE A F E c N (succ k)) N N) N N) N N ≐ one :=
    sameBit_of_same
      (chain (pull_congr (same_refl G' N N) (same_of_eq (henselF_succ A F E c N k)))
        (chain hstep (matAdd_congr (same_refl G N N)
          (matScale_congr
            (qmul_congr (.eqRefl (qmul qfour δ)) (henselC_succ A F E c N k).eqSymm)
            (same_of_eq (henselE_succ A F E c N k).eqSymm)))))
  have h2 : Γ ⊢[PRAAx]
      sameBit (adjoint (henselE A F E c N (succ k)) N N) (henselE A F E c N (succ k)) N N ≐ one :=
    sameBit_of_same
      (chain (same_of_eq (adjoint_congr_self (henselE_succ A F E c N k)))
        (chain (henselNextDefect_self_adjoint hA hE_k hpt_k)
          (same_of_eq (henselE_succ A F E c N k).eqSymm)))
  have h3 : Γ ⊢[PRAAx] point (henselC A F E c N (succ k)) ≐ henselC A F E c N (succ k) :=
    (point_congr (henselC_succ A F E c N k)).eqTrans
      (((point_mul _ _).eqTrans (qmul_congr hpt_k hpt_k)).eqTrans
        (henselC_succ A F E c N k).eqSymm)
  have hpw : Γ ⊢[PRAAx] pw two (succ k) ≐ pw two k + pw two k :=
    (pw_succ two k).eqTrans (by simp only [two]; ipra_ring)
  have h4 : Γ ⊢[PRAAx] henselC A F E c N (succ k) ≐ power c (pw two (succ k)) :=
    ((henselC_succ A F E c N k).eqTrans (qmul_congr hpow_k hpow_k)).eqTrans
      ((power_add c (pw two k) (pw two k)).eqSymm.eqTrans
        (congrAp2 powerF hpw.eqSymm (.eqRefl c)))
  exact .andI h1 (.andI h2 (.andI h3 h4))

theorem coded_hensel_iterate {G' A G F E δ c N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hδ : Γ ⊢[PRAAx] point δ ≐ δ)
    (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale δ (matId N) N N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale δ (matId N) N N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N)
      (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N) N N)
    (k : PTm n) :
    Γ ⊢[PRAAx]
      same (pull G' (henselF A F E c N k) N)
        (matAdd G (matScale (qmul (qmul qfour δ) (power c (pw two k))) (henselE A F E c N k) N N)
          N N) N N ⋏
      (same (adjoint (henselE A F E c N k) N N) (henselE A F E c N k) N N ⋏
        henselC A F E c N k ≐ power c (pw two k)) := by
  have hA_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (adjoint (Syn.shift A) (Syn.shift N) (Syn.shift N))
        (Syn.shift A) (Syn.shift N) (Syn.shift N) := by
    simpa [Fm.shift, Syn.shift, subst_same, subst_adjoint] using hA.shift
  have hδ_sh : Γ.map Fm.shift ⊢[PRAAx] point (Syn.shift δ) ≐ Syn.shift δ := by
    simpa [Fm.shift, Syn.shift, subst_point] using hδ.shift
  have hAG_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (rightMap (Syn.shift A) (Syn.shift G) (Syn.shift N) (Syn.shift N) (Syn.shift N))
        (matScale (Syn.shift δ) (matId (Syn.shift N)) (Syn.shift N) (Syn.shift N))
        (Syn.shift N) (Syn.shift N) := by
    simpa [Fm.shift, Syn.shift, subst_same, subst_rightMap, subst_matScale, subst_matId] using
      hAG.shift
  have hGA_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (rightMap (Syn.shift G) (Syn.shift A) (Syn.shift N) (Syn.shift N) (Syn.shift N))
        (matScale (Syn.shift δ) (matId (Syn.shift N)) (Syn.shift N) (Syn.shift N))
        (Syn.shift N) (Syn.shift N) := by
    simpa [Fm.shift, Syn.shift, subst_same, subst_rightMap, subst_matScale, subst_matId] using
      hGA.shift
  have hA_sh' : (henselInv (Syn.shift G') (Syn.shift A) (Syn.shift G) (Syn.shift F)
      (Syn.shift E) (Syn.shift δ) (Syn.shift c) (Syn.shift N) (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
      same (adjoint (Syn.shift A) (Syn.shift N) (Syn.shift N))
        (Syn.shift A) (Syn.shift N) (Syn.shift N) := hA_sh.wk
  have hδ_sh' : (henselInv (Syn.shift G') (Syn.shift A) (Syn.shift G) (Syn.shift F)
      (Syn.shift E) (Syn.shift δ) (Syn.shift c) (Syn.shift N) (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
      point (Syn.shift δ) ≐ Syn.shift δ := hδ_sh.wk
  have hAG_sh' : (henselInv (Syn.shift G') (Syn.shift A) (Syn.shift G) (Syn.shift F)
      (Syn.shift E) (Syn.shift δ) (Syn.shift c) (Syn.shift N) (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
      same (rightMap (Syn.shift A) (Syn.shift G) (Syn.shift N) (Syn.shift N) (Syn.shift N))
        (matScale (Syn.shift δ) (matId (Syn.shift N)) (Syn.shift N) (Syn.shift N))
        (Syn.shift N) (Syn.shift N) := hAG_sh.wk
  have hGA_sh' : (henselInv (Syn.shift G') (Syn.shift A) (Syn.shift G) (Syn.shift F)
      (Syn.shift E) (Syn.shift δ) (Syn.shift c) (Syn.shift N) (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
      same (rightMap (Syn.shift G) (Syn.shift A) (Syn.shift N) (Syn.shift N) (Syn.shift N))
        (matScale (Syn.shift δ) (matId (Syn.shift N)) (Syn.shift N) (Syn.shift N))
        (Syn.shift N) (Syn.shift N) := hGA_sh.wk
  have all : Γ ⊢[PRAAx] .all
      (henselInv (Syn.shift G') (Syn.shift A) (Syn.shift G) (Syn.shift F)
        (Syn.shift E) (Syn.shift δ) (Syn.shift c) (Syn.shift N) (var 0)) := by
    ipra_qfind
      (henselInv_QF (Syn.shift G') (Syn.shift A) (Syn.shift G) (Syn.shift F)
        (Syn.shift E) (Syn.shift δ) (Syn.shift c) (Syn.shift N) (var 0))
      [subst_henselInv]
    · exact henselInv_zero hE hc hF
    · exact henselInv_step hA_sh' hδ_sh' hAG_sh' hGA_sh' Prf.hyp0
  have hk : Γ ⊢[PRAAx] henselInv G' A G F E δ c N k := by
    ipra_simpa_inst [subst_henselInv] using all.allE k
  have hpow : Γ ⊢[PRAAx] henselC A F E c N k ≐ power c (pw two k) := hk.andE₂.andE₂.andE₂
  have h1 := chain (same_of_sameBit hk.andE₁)
    (matAdd_congr (same_refl G N N)
      (matScale_congr (qmul_congr (.eqRefl (qmul qfour δ)) hpow)
        (same_refl (henselE A F E c N k) N N)))
  have h2 := same_of_sameBit hk.andE₂.andE₁
  exact .andI h1 (.andI h2 hpow)

#print axioms henselNextDefect_self_adjoint
#print axioms coded_hensel_step
#print axioms coded_hensel_iterate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHenselLift
