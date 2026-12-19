import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryTactic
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
open GaussianRationalConjugation (point point_add point_mul point_one point_canonical
  point_represents native_one)
open GaussianRationalHorner (qadd qmul canonical ofGaussian ofGaussian_canonical
  ofGaussian_represents represents_congr canonical_unique)
open GaussianRationalMetric (qsub)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr subst_qone)
open SpreadCodedMatrixAlgebra (matAdd matSub matScale matId matAdd_congr matSub_congr matScale_congr
  matAdd_canonical matId_canonical canonical_of_self_adjoint rightMap_add_left rightMap_add_right
  rightMap_sub_left rightMap_sub_right rightMap_scale_left rightMap_scale_right rightMap_id_left
  rightMap_id_right matScale_mul matScale_one same_refl adjoint_id adjoint_sub adjoint_scale
  self_adjoint_sub self_adjoint_scale self_adjoint_sandwich subst_matAdd subst_matSub subst_matScale
  subst_matId)
open SpreadMatrixTrace (same row flip chain pre post assoc star reverse_product subst_same)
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

theorem mul_EA_G {G A E d N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale d (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (rightMap (rightMap E A N N N) G N N N) (matScale d E N N) N N := by
  have h1 := assoc (Γ := Γ) E A G N N N N
  have h2 := pre E N hAG
  have h3 := rightMap_scale_right (Γ := Γ) d E (matId N) N N N
  have h4 := matScale_congr (.eqRefl d) (rightMap_id_right E N N (canonical_of_self_adjoint hE))
  exact chain h1 (chain h2 (chain h3 h4))

/-- For self-adjoint factors, taking the adjoint of `B - b A E` reverses the two factors. -/
theorem adjoint_correction {B A E b N : PTm n}
    (hB : Γ ⊢[PRAAx] same (adjoint B N N) B N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hb : Γ ⊢[PRAAx] point b ≐ b) :
    Γ ⊢[PRAAx] same (adjoint (matSub B (matScale b (rightMap A E N N N) N N) N N) N N)
      (matSub B (matScale b (rightMap E A N N N) N N) N N) N N :=
  chain (adjoint_sub _ _ N N) (matSub_congr hB
    (chain (adjoint_scale b _ N N) (matScale_congr hb
      (chain (reverse_product A E N N N) (chain (post (adjoint A N N) N hE) (pre E N hA))))))

/-- The two lifting steps differ in the coefficients `a` and `b`. Keep them
independent in the common expansion `(G + a E)(b A E) = b(d E) + b(a Q)`. -/
theorem mul_scaled_AE {G A E d N : PTm n} (a b : PTm n)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matScale d (matId N) N N) N N) :
    Γ ⊢[PRAAx] same
      (rightMap (matAdd G (matScale a E N N) N N) (matScale b (rightMap A E N N N) N N) N N N)
      (matAdd (matScale b (matScale d E N N) N N)
        (matScale b (matScale a (quad A E N) N N) N N) N N) N N := by
  let AE := rightMap A E N N N
  have hGAE : Γ ⊢[PRAAx] same (rightMap G AE N N N) (matScale d E N N) N N :=
    chain (flip (assoc G A E N N N N)) (chain (post E N hGA)
      (chain (rightMap_scale_left d (matId N) E N N N)
        (matScale_congr (.eqRefl d) (rightMap_id_left E N N (canonical_of_self_adjoint hE)))))
  exact chain (rightMap_add_left _ _ _ N N N) (matAdd_congr
    (chain (rightMap_scale_right b G AE N N N) (matScale_congr (.eqRefl b) hGAE))
    (chain (rightMap_scale_right b (matScale a E N N) AE N N N)
      (matScale_congr (.eqRefl b) (rightMap_scale_left a E AE N N N))))

/-- Acting by `E A` sends the linear and quadratic terms to the quadratic
and cubic terms, preserving their scalar coefficients. -/
theorem mul_EA_defect (A E x y N : PTm n) :
    Γ ⊢[PRAAx] same
      (rightMap (rightMap E A N N N)
        (matSub (matScale x E N N) (matScale y (quad A E N) N N) N N) N N N)
      (matSub (matScale x (quad A E N) N N) (matScale y (cubic A E N) N N) N N) N N := by
  let EA := rightMap E A N N N
  exact chain (rightMap_sub_right EA _ _ N N N) (matSub_congr
    (chain (rightMap_scale_right x EA E N N N) (matScale_congr (.eqRefl x) (assoc E A E N N N N)))
    (chain (rightMap_scale_right y EA (quad A E N) N N N)
      (matScale_congr (.eqRefl y) (assoc E A (quad A E N) N N N N))))

/-! ## Compact Scalar Algebra Helpers -/

private theorem scalar_step1 (d c g e q : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul (qmul qtwo d) (qadd g (qmul c e)))
      (qadd (qmul c (qmul d e)) (qmul c (qmul c q))) ≐
      qadd (qmul (qmul qtwo d) g) (qsub (qmul (qmul d c) e) (qmul (qmul c c) q)) := by
  ipra_gauss_eq using [qtwo]

private theorem scalar_step2 (d c g e q cub : PTm n) :
    Γ ⊢[PRAAx] qsub
      (qmul (qmul qtwo d) (qadd (qmul (qmul qtwo d) g) (qsub (qmul (qmul d c) e) (qmul (qmul c c) q))))
      (qmul c (qadd (qmul (qmul qtwo d) (qmul d e)) (qsub (qmul (qmul d c) q) (qmul (qmul c c) cub)))) ≐
      qadd (qmul (qmul qfour (qmul d d)) g) (qmul (qmul c c) (qsub (qmul c cub) (qmul (qmul qthree d) q))) := by
  ipra_gauss_eq using [qfour, qthree, qtwo]

private theorem scalar_unit_half (c ae cid : PTm n) :
    Γ ⊢[PRAAx] qmul qhalf (qsub (qmul (qmul qtwo qone) cid) (qmul c ae)) ≐
      qsub cid (qmul (qmul qhalf c) ae) := by
  ipra_gauss_eq using [qtwo, qhalf]

private theorem scalar_unit_res (c g q cub : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul qhalf qhalf)
      (qadd (qmul (qmul qfour (qmul qone qone)) g)
        (qmul (qmul c c) (qsub (qmul c cub) (qmul (qmul qthree qone) q)))) ≐
      qadd g (qmul (qmul c c)
        (qsub (qmul (qmul (qmul qhalf qhalf) c) cub) (qmul (qmul qthree (qmul qhalf qhalf)) q))) := by
  ipra_gauss_eq using [qfour, qthree, qhalf, qtwo]

private theorem step_right_simplify (d c G E Q N : PTm n) :
    Γ ⊢[PRAAx] same
      (matSub (matScale (qmul qtwo d) (matAdd G (matScale c E N N) N N) N N)
        (matAdd (matScale c (matScale d E N N) N N) (matScale c (matScale c Q N N) N N) N N) N N)
      (matAdd (matScale (qmul qtwo d) G N N)
        (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N) N N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matSub,subst_matAdd,subst_matScale,subst_qtwo]
  ipra_matrix_entry hi hj
  exact scalar_step1 _ _ _ _ _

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
  ipra_matrix_entry hi hj
  exact scalar_step2 _ _ _ _ _ _

private theorem unit_half_simplify (c AE N : PTm n) :
    Γ ⊢[PRAAx] same (matSub (matId N) (matScale (qmul qhalf c) AE N N) N N)
      (matScale qhalf
        (matSub (matScale (qmul qtwo qone) (matId N) N N) (matScale c AE N N) N N) N N) N N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matSub,subst_matScale,subst_matId,subst_qhalf,subst_qtwo,subst_qone]
  ipra_matrix_entry hi hj
  exact (scalar_unit_half _ _ _).eqSymm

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
  ipra_matrix_entry hi hj
  exact scalar_unit_res _ _ _ _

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
  have hAdjK : Γ ⊢[PRAAx] same (adjoint K N N) Kstar N N :=
    adjoint_correction (self_adjoint_scale h2d (adjoint_id N)) hA hE hc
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
    exact chain hr0 (matSub_congr hr1 (mul_scaled_AE c c hE hGA))
  have hRight := chain hRight0 (step_right_simplify d c G E Q N)
  -- Simplify (EA) R to S = 2d (d E) + (dc Q - c² Cub)
  let S := matAdd (matScale (qmul qtwo d) (matScale d E N N) N N)
    (matSub (matScale (qmul d c) Q N N) (matScale (qmul c c) Cub N N) N N) N N
  have hEA_R : Γ ⊢[PRAAx] same (rightMap EA R N N N) S N N := by
    have s0 := rightMap_add_right (Γ := Γ) EA (matScale (qmul qtwo d) G N N)
      (matSub (matScale (qmul d c) E N N) (matScale (qmul c c) Q N N) N N) N N N
    have s1 := chain (rightMap_scale_right (Γ := Γ) (qmul qtwo d) EA G N N N)
      (matScale_congr (.eqRefl _) (mul_EA_G hE hAG))
    exact chain s0 (matAdd_congr s1 (mul_EA_defect A E _ _ N))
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
