import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedHermitianNewton

/-! Iterated variable-rank Hermitian Newton lifting for coded Gaussian rational
tables of arbitrary rank `N : PTm n`: defining the `k`-step lift state
`(F_k, E_k, c_k)` via `rec2` (`F_{k+1} = unitCorrect A E_k F_k c_k N`,
`E_{k+1} = unitNextDefect A E_k c_k N`, `c_{k+1} = qmul c_k c_k`), and proving by
quantifier-free induction (`sameBit`) that `F_k* G' F_k = G + c^(2^k) E_k` with
`E_k` self-adjoint for every `k : PTm n`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHermitianLift

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point point_mul point_congr point_canonical subst_point)
open GaussianRationalHorner (qmul subst_qmul canonical_congr)
open GaussianRationalPowerAlgebra (power_one power_add)
open GaussianRationalReciprocal (power powerF subst_power)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open SpreadCodedHermitianNewton (unitCorrect unitNextDefect subst_unitCorrect
  subst_unitNextDefect unitNextDefect_self_adjoint pull_congr coded_hermitian_newton_unit_step)
open SpreadCodedMatrixAlgebra (matAdd matScale matId matAdd_congr matScale_congr sameBit
  subst_sameBit subst_matAdd subst_matScale subst_matId same_of_sameBit sameBit_of_same same_refl)
open SpreadMatrixTrace (same row chain subst_same)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Packed State and Primitive-Recursive Iteration -/

def param (A F E c N : PTm n) : PTm n := pairT (pairT A N) (pairT F (pairT E c))
def pA (p : PTm n) : PTm n := fstT (fstT p)
def pN (p : PTm n) : PTm n := sndT (fstT p)
def sF (st : PTm n) : PTm n := fstT st
def sE (st : PTm n) : PTm n := fstT (sndT st)
def sC (st : PTm n) : PTm n := sndT (sndT st)

ipra_subst param
ipra_subst pA
ipra_subst pN
ipra_subst sF
ipra_subst sE
ipra_subst sC

private def liftBase : PTm 1 := sndT (var 0)

private def liftStep : PTm 3 :=
  pairT (unitCorrect (pA (var 2)) (sE (var 1)) (sF (var 1)) (sC (var 1)) (pN (var 2)))
    (pairT (unitNextDefect (pA (var 2)) (sE (var 1)) (sC (var 1)) (pN (var 2)))
      (qmul (sC (var 1)) (sC (var 1))))

def liftState (A F E c N k : PTm n) : PTm n := ap2 (rec2 liftBase liftStep) k (param A F E c N)
def liftF (A F E c N k : PTm n) : PTm n := sF (liftState A F E c N k)
def liftE (A F E c N k : PTm n) : PTm n := sE (liftState A F E c N k)
def liftC (A F E c N k : PTm n) : PTm n := sC (liftState A F E c N k)

ipra_subst liftState [subst_ap2]
ipra_subst liftF
ipra_subst liftE
ipra_subst liftC

private theorem pA_param (A F E c N : PTm n) : Γ ⊢[PRAAx] pA (param A F E c N) ≐ A :=
  (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)

private theorem pN_param (A F E c N : PTm n) : Γ ⊢[PRAAx] pN (param A F E c N) ≐ N :=
  (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)

private theorem congrPair {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pairT a b ≐ pairT a' b' :=
  congrAdd (congrMul (congrAdd ha hb) (congrAdd ha hb)) ha

private theorem unitCorrect_congr_AN {A A' E F c N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] unitCorrect A E F c N ≐ unitCorrect A' E F c N' := by
  ipra_congr (unitCorrect (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hA, .eqRefl E, .eqRefl F, .eqRefl c, hN] using [subst_unitCorrect]

private theorem unitNextDefect_congr_AN {A A' E c N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] unitNextDefect A E c N ≐ unitNextDefect A' E c N' := by
  ipra_congr (unitNextDefect (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hA, .eqRefl E, .eqRefl c, hN] using [subst_unitNextDefect]

theorem liftState_zero (A F E c N : PTm n) :
    Γ ⊢[PRAAx] liftState A F E c N zero ≐ pairT F (pairT E c) := by
  refine (rec2_zero liftBase liftStep (param A F E c N)).eqTrans ?_
  simp only [liftBase, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  exact snd_pair _ _

theorem liftF_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] liftF A F E c N zero ≐ F :=
  (congrFst (liftState_zero A F E c N)).eqTrans (fst_pair F (pairT E c))

private theorem liftSnd_zero (A F E c N : PTm n) :
    Γ ⊢[PRAAx] sndT (liftState A F E c N zero) ≐ pairT E c :=
  (congrSnd (liftState_zero A F E c N)).eqTrans (snd_pair F (pairT E c))

theorem liftE_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] liftE A F E c N zero ≐ E :=
  (congrFst (liftSnd_zero A F E c N)).eqTrans (fst_pair E c)

theorem liftC_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] liftC A F E c N zero ≐ c :=
  (congrSnd (liftSnd_zero A F E c N)).eqTrans (snd_pair E c)

theorem liftState_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] liftState A F E c N (succ k) ≐
      pairT (unitCorrect A (liftE A F E c N k) (liftF A F E c N k) (liftC A F E c N k) N)
        (pairT (unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N)
          (qmul (liftC A F E c N k) (liftC A F E c N k))) := by
  refine (rec2_succ liftBase liftStep k (param A F E c N)).eqTrans ?_
  simp only [liftStep, subst_pairT, subst_unitCorrect, subst_unitNextDefect, subst_qmul,
    subst_pA, subst_pN, subst_sF, subst_sE, subst_sC, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact congrPair (unitCorrect_congr_AN (pA_param A F E c N) (pN_param A F E c N))
    (congrPair (unitNextDefect_congr_AN (pA_param A F E c N) (pN_param A F E c N)) (.eqRefl _))

theorem liftF_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] liftF A F E c N (succ k) ≐
      unitCorrect A (liftE A F E c N k) (liftF A F E c N k) (liftC A F E c N k) N :=
  (congrFst (liftState_succ A F E c N k)).eqTrans
    (fst_pair (unitCorrect A (liftE A F E c N k) (liftF A F E c N k) (liftC A F E c N k) N)
      (pairT (unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N)
        (qmul (liftC A F E c N k) (liftC A F E c N k))))

private theorem liftSnd_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] sndT (liftState A F E c N (succ k)) ≐
      pairT (unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N)
        (qmul (liftC A F E c N k) (liftC A F E c N k)) :=
  (congrSnd (liftState_succ A F E c N k)).eqTrans
    (snd_pair (unitCorrect A (liftE A F E c N k) (liftF A F E c N k) (liftC A F E c N k) N)
      (pairT (unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N)
        (qmul (liftC A F E c N k) (liftC A F E c N k))))

theorem liftE_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] liftE A F E c N (succ k) ≐
      unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N :=
  (congrFst (liftSnd_succ A F E c N k)).eqTrans
    (fst_pair (unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N)
      (qmul (liftC A F E c N k) (liftC A F E c N k)))

theorem liftC_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] liftC A F E c N (succ k) ≐ qmul (liftC A F E c N k) (liftC A F E c N k) :=
  (congrSnd (liftSnd_succ A F E c N k)).eqTrans
    (snd_pair (unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N)
      (qmul (liftC A F E c N k) (liftC A F E c N k)))

/-! ## Quantifier-Free Invariant and Quadratic Convergence -/

theorem same_of_eq {T T' M N : PTm n} (h : Γ ⊢[PRAAx] T ≐ T') :
    Γ ⊢[PRAAx] same T T' M N := by
  unfold same row
  ipra_enter [hi,hj] with [h]
  exact cell_congr h (.eqRefl _) (.eqRefl _)

private theorem adjoint_congr_self {E E' N : PTm n} (h : Γ ⊢[PRAAx] E ≐ E') :
    Γ ⊢[PRAAx] adjoint E N N ≐ adjoint E' N N := by
  ipra_congr (adjoint (var 0) (var 1) (var 2) : PTm 3) with [h, .eqRefl N, .eqRefl N]
    using [subst_adjoint]

def inv (G' A G F E c N k : PTm n) : Fm PTm n :=
  sameBit (pull G' (liftF A F E c N k) N)
    (matAdd G (matScale (liftC A F E c N k) (liftE A F E c N k) N N) N N) N N ≐ one ⋏
  (sameBit (adjoint (liftE A F E c N k) N N) (liftE A F E c N k) N N ≐ one ⋏
    (point (liftC A F E c N k) ≐ liftC A F E c N k ⋏
      liftC A F E c N k ≐ power c (pw two k)))

ipra_subst inv [subst_sameBit, subst_pull, subst_matAdd, subst_matScale, subst_adjoint,
  subst_point, subst_power, subst_ap2, subst_liftF, subst_liftE, subst_liftC]

private theorem inv_QF (G' A G F E c N k : PTm n) : (inv G' A G F E c N k).QF := by
  unfold inv
  exact ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩

private theorem inv_zero {G' A G F E c N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hF : Γ ⊢[PRAAx] same (pull G' F N) (matAdd G (matScale c E N N) N N) N N) :
    Γ ⊢[PRAAx] inv G' A G F E c N zero := by
  have hF0 : Γ ⊢[PRAAx] same (liftF A F E c N zero) F N N :=
    same_of_eq (liftF_zero A F E c N)
  have h1 : Γ ⊢[PRAAx]
      sameBit (pull G' (liftF A F E c N zero) N)
        (matAdd G (matScale (liftC A F E c N zero) (liftE A F E c N zero) N N) N N) N N ≐ one :=
    sameBit_of_same
      (chain (pull_congr (same_refl G' N N) hF0)
        (chain hF (matAdd_congr (same_refl G N N)
          (matScale_congr (liftC_zero A F E c N).eqSymm (same_of_eq (liftE_zero A F E c N).eqSymm)))))
  have h2 : Γ ⊢[PRAAx]
      sameBit (adjoint (liftE A F E c N zero) N N) (liftE A F E c N zero) N N ≐ one :=
    sameBit_of_same
      (chain (same_of_eq (adjoint_congr_self (liftE_zero A F E c N)))
        (chain hE (same_of_eq (liftE_zero A F E c N).eqSymm)))
  have h3 : Γ ⊢[PRAAx] point (liftC A F E c N zero) ≐ liftC A F E c N zero :=
    (point_congr (liftC_zero A F E c N)).eqTrans (hc.eqTrans (liftC_zero A F E c N).eqSymm)
  have h4 : Γ ⊢[PRAAx] liftC A F E c N zero ≐ power c (pw two zero) :=
    (liftC_zero A F E c N).eqTrans
      ((power_one c (canonical_congr hc.eqSymm (point_canonical c))).eqSymm.eqTrans
        (congrAp2 powerF (pw_zero two).eqSymm (.eqRefl c)))
  exact .andI h1 (.andI h2 (.andI h3 h4))

private theorem inv_step {G' A G F E c N k : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matId N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matId N) N N)
    (hih : Γ ⊢[PRAAx] inv G' A G F E c N k) :
    Γ ⊢[PRAAx] inv G' A G F E c N (succ k) := by
  have hF_k := same_of_sameBit hih.andE₁
  have hE_k := same_of_sameBit hih.andE₂.andE₁
  have hpt_k := hih.andE₂.andE₂.andE₁
  have hpow_k := hih.andE₂.andE₂.andE₂
  have hstep := coded_hermitian_newton_unit_step hE_k hA hpt_k hAG hGA hF_k
  have h1 := sameBit_of_same
    (chain (pull_congr (same_refl G' N N) (same_of_eq (liftF_succ A F E c N k)))
      (chain hstep (matAdd_congr (same_refl G N N)
        (matScale_congr (liftC_succ A F E c N k).eqSymm
          (same_of_eq (liftE_succ A F E c N k).eqSymm)))))
  have h2 := sameBit_of_same
    (chain (same_of_eq (adjoint_congr_self (liftE_succ A F E c N k)))
      (chain (unitNextDefect_self_adjoint hA hE_k hpt_k)
        (same_of_eq (liftE_succ A F E c N k).eqSymm)))
  have h3 := (point_congr (liftC_succ A F E c N k)).eqTrans
    (((point_mul _ _).eqTrans (qmul_congr hpt_k hpt_k)).eqTrans (liftC_succ A F E c N k).eqSymm)
  have hpw : Γ ⊢[PRAAx] pw two (succ k) ≐ pw two k + pw two k :=
    (pw_succ two k).eqTrans (by simp only [two]; ipra_ring)
  have h4 := ((liftC_succ A F E c N k).eqTrans (qmul_congr hpow_k hpow_k)).eqTrans
    ((power_add c (pw two k) (pw two k)).eqSymm.eqTrans (congrAp2 powerF hpw.eqSymm (.eqRefl c)))
  exact .andI h1 (.andI h2 (.andI h3 h4))

theorem coded_hermitian_newton_iterate {G' A G F E c N : PTm n}
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N)
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hc : Γ ⊢[PRAAx] point c ≐ c)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matId N) N N)
    (hGA : Γ ⊢[PRAAx] same (rightMap G A N N N) (matId N) N N)
    (hF : Γ ⊢[PRAAx] same (pull G' F N) (matAdd G (matScale c E N N) N N) N N)
    (k : PTm n) :
    Γ ⊢[PRAAx]
      same (pull G' (liftF A F E c N k) N)
        (matAdd G (matScale (power c (pw two k)) (liftE A F E c N k) N N) N N) N N ⋏
      (same (adjoint (liftE A F E c N k) N N) (liftE A F E c N k) N N ⋏
        liftC A F E c N k ≐ power c (pw two k)) := by
  have hA_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (adjoint (Syn.shift A) (Syn.shift N) (Syn.shift N))
        (Syn.shift A) (Syn.shift N) (Syn.shift N) := by
    simpa [Fm.shift, Syn.shift, subst_same, subst_adjoint] using hA.shift
  have hAG_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (rightMap (Syn.shift A) (Syn.shift G) (Syn.shift N) (Syn.shift N) (Syn.shift N))
        (matId (Syn.shift N)) (Syn.shift N) (Syn.shift N) := by
    simpa [Fm.shift, Syn.shift, subst_same, subst_rightMap, subst_matId] using hAG.shift
  have hGA_sh : Γ.map Fm.shift ⊢[PRAAx]
      same (rightMap (Syn.shift G) (Syn.shift A) (Syn.shift N) (Syn.shift N) (Syn.shift N))
        (matId (Syn.shift N)) (Syn.shift N) (Syn.shift N) := by
    simpa [Fm.shift, Syn.shift, subst_same, subst_rightMap, subst_matId] using hGA.shift
  have all : Γ ⊢[PRAAx] .all
      (inv (Syn.shift G') (Syn.shift A) (Syn.shift G) (Syn.shift F) (Syn.shift E)
        (Syn.shift c) (Syn.shift N) (var 0)) := by
    ipra_qfind
      (inv_QF (Syn.shift G') (Syn.shift A) (Syn.shift G) (Syn.shift F)
        (Syn.shift E) (Syn.shift c) (Syn.shift N) (var 0))
      [subst_inv]
    · exact inv_zero hE hc hF
    · exact inv_step hA_sh.wk hAG_sh.wk hGA_sh.wk Prf.hyp0
  have hk : Γ ⊢[PRAAx] inv G' A G F E c N k := by
    ipra_simpa_inst [subst_inv] using all.allE k
  have hpow := hk.andE₂.andE₂.andE₂
  have h1 := chain (same_of_sameBit hk.andE₁)
    (matAdd_congr (same_refl G N N) (matScale_congr hpow (same_refl (liftE A F E c N k) N N)))
  have h2 := same_of_sameBit hk.andE₂.andE₁
  exact .andI h1 (.andI h2 hpow)

#print axioms coded_hermitian_newton_iterate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHermitianLift
