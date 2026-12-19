import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianHermitianNewton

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
open GaussianRationalConjugation (point point_add point_mul point_congr point_canonical subst_point)
open GaussianRationalHorner (qadd qmul canonical_congr subst_qadd subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerAlgebra (power_one power_add)
open GaussianRationalReciprocal (power powerF subst_power)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr subst_qone)
open GaussianScalarColumnSelection (cell_congr)
open SpreadCodedMatrixAlgebra (matAdd matSub matScale matId matAdd_congr matSub_congr matScale_congr
  matAdd_canonical rightMap_add_right rightMap_sub_left rightMap_sub_right rightMap_scale_left
  rightMap_id_left rightMap_id_right sameBit subst_sameBit same_of_sameBit sameBit_of_same same_refl
  adjoint_id self_adjoint_sub self_adjoint_scale subst_matAdd subst_matSub subst_matScale
  subst_matId)
open SpreadCodedHermitianNewton (qtwo qthree qfour subst_qtwo subst_qthree subst_qfour point_qtwo
  point_qthree quad cubic subst_quad subst_cubic quad_self_adjoint cubic_self_adjoint pull_congr
  mul_EA_G adjoint_correction mul_scaled_AE mul_EA_defect)
open SpreadMatrixTrace (same row chain pre post subst_same)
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

private theorem hensel_scalar_right (δ c g e q : PTm n) :
    Γ ⊢[PRAAx]
      qsub (qadd g (qmul (qmul (qmul qfour δ) c) e))
        (qadd (qmul (qmul qtwo c) (qmul δ e))
          (qmul (qmul qtwo c) (qmul (qmul (qmul qfour δ) c) q))) ≐
      qadd g (qsub (qmul (qmul (qmul qtwo δ) c) e)
        (qmul (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) q)) := by
  ipra_gauss_eq using [qfour, qtwo]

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
  ipra_gauss_eq using [qfour, qthree, qtwo]

/-! ## Matrix Transport Helpers -/

private theorem hensel_right_simplify (δ c G E Q N : PTm n) :
    Γ ⊢[PRAAx] same
      (matSub (matAdd G (matScale (qmul (qmul qfour δ) c) E N N) N N)
        (matAdd (matScale (qmul qtwo c) (matScale δ E N N) N N)
          (matScale (qmul qtwo c) (matScale (qmul (qmul qfour δ) c) Q N N) N N) N N) N N)
      (matAdd G (matSub (matScale (qmul (qmul qtwo δ) c) E N N)
        (matScale (qmul (qmul qtwo (qmul qfour δ)) (qmul c c)) Q N N) N N) N N) N N := by
  unfold same row
  ipra_enter [hi, hj] using [subst_matSub, subst_matAdd, subst_matScale, subst_qtwo, subst_qfour]
  ipra_matrix_entry hi hj
  exact hensel_scalar_right _ _ _ _ _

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
  ipra_matrix_entry hi hj
  exact hensel_scalar_final _ _ _ _ _ _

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
  have hAdjK : Γ ⊢[PRAAx] same (adjoint K N N) Kstar N N :=
    adjoint_correction (adjoint_id N) hA hE h2c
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
    exact chain hr0 (matSub_congr hr1 (mul_scaled_AE (qmul (qmul qfour δ) c) (qmul qtwo c) hE hGA))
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
    exact chain s0 (matAdd_congr s1 (mul_EA_defect A E _ _ N))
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
  have hk : Γ ⊢[PRAAx] henselInv G' A G F E δ c N k := by
    ipra_induct k (henselInv_QF _ _ _ _ _ _ _ _ _) using [subst_henselInv]
    · exact henselInv_zero hE hc hF
    · ipra_step [ih] with [hA, hδ, hAG, hGA] using
        [subst_same, subst_adjoint, subst_point, subst_rightMap, subst_matScale, subst_matId]
      exact henselInv_step hA hδ hAG hGA ih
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
