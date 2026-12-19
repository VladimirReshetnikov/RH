import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianHermitianState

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
open GaussianRationalConjugation (point subst_point)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedHermitianNewton (unitCorrect unitNextDefect subst_unitCorrect
  subst_unitNextDefect unitNextDefect_self_adjoint coded_hermitian_newton_unit_step)
open SpreadCodedMatrixAlgebra (matAdd matScale matId matAdd_congr matScale_congr sameBit
  subst_sameBit subst_matAdd subst_matScale subst_matId same_of_sameBit same_refl)
open SpreadMatrixTrace (same chain subst_same)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Packed State and Primitive-Recursive Iteration -/

private def liftStep : PTm 3 :=
  pairT (unitCorrect (pA (var 2)) (sE (var 1)) (sF (var 1)) (sC (var 1)) (pN (var 2)))
    (pairT (unitNextDefect (pA (var 2)) (sE (var 1)) (sC (var 1)) (pN (var 2)))
      (qmul (sC (var 1)) (sC (var 1))))

def liftState (A F E c N k : PTm n) : PTm n := ap2 (rec2 stateBase liftStep) k (param A F E c N)
def liftF (A F E c N k : PTm n) : PTm n := sF (liftState A F E c N k)
def liftE (A F E c N k : PTm n) : PTm n := sE (liftState A F E c N k)
def liftC (A F E c N k : PTm n) : PTm n := sC (liftState A F E c N k)

ipra_subst liftState [subst_ap2]
ipra_subst liftF
ipra_subst liftE
ipra_subst liftC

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
    Γ ⊢[PRAAx] liftState A F E c N zero ≐ pairT F (pairT E c) :=
  state_zero liftStep A F E c N

theorem liftF_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] liftF A F E c N zero ≐ F :=
  read_F (liftState_zero A F E c N)

theorem liftE_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] liftE A F E c N zero ≐ E :=
  read_E (liftState_zero A F E c N)

theorem liftC_zero (A F E c N : PTm n) : Γ ⊢[PRAAx] liftC A F E c N zero ≐ c :=
  read_C (liftState_zero A F E c N)

theorem liftState_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] liftState A F E c N (succ k) ≐
      pairT (unitCorrect A (liftE A F E c N k) (liftF A F E c N k) (liftC A F E c N k) N)
        (pairT (unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N)
          (qmul (liftC A F E c N k) (liftC A F E c N k))) := by
  refine (rec2_succ stateBase liftStep k (param A F E c N)).eqTrans ?_
  simp only [liftStep, subst_pairT, subst_unitCorrect, subst_unitNextDefect, subst_qmul,
    subst_pA, subst_pN, subst_sF, subst_sE, subst_sC, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact Common.congrPairT (unitCorrect_congr_AN (pA_param A F E c N) (pN_param A F E c N))
    (Common.congrPairT (unitNextDefect_congr_AN (pA_param A F E c N) (pN_param A F E c N)) (.eqRefl _))

theorem liftF_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] liftF A F E c N (succ k) ≐
      unitCorrect A (liftE A F E c N k) (liftF A F E c N k) (liftC A F E c N k) N :=
  read_F (liftState_succ A F E c N k)

theorem liftE_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] liftE A F E c N (succ k) ≐
      unitNextDefect A (liftE A F E c N k) (liftC A F E c N k) N :=
  read_E (liftState_succ A F E c N k)

theorem liftC_succ (A F E c N k : PTm n) :
    Γ ⊢[PRAAx] liftC A F E c N (succ k) ≐ qmul (liftC A F E c N k) (liftC A F E c N k) :=
  read_C (liftState_succ A F E c N k)

/-! ## Quantifier-Free Invariant and Quadratic Convergence -/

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
  have h1 := pullback_bit (liftF_zero A F E c N) (liftE_zero A F E c N)
    (liftC_zero A F E c N) hF
  have h2 := adjoint_bit (liftE_zero A F E c N) hE
  exact .andI h1 (.andI h2 (scalar_zero (liftC_zero A F E c N) hc))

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
  have h1 := pullback_bit (liftF_succ A F E c N k) (liftE_succ A F E c N k)
    (liftC_succ A F E c N k) hstep
  have h2 := adjoint_bit (liftE_succ A F E c N k) (unitNextDefect_self_adjoint hA hE_k hpt_k)
  exact .andI h1 (.andI h2 (scalar_succ (liftC_succ A F E c N k) hpt_k hpow_k))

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
  have hk : Γ ⊢[PRAAx] inv G' A G F E c N k := by
    ipra_induct k (inv_QF _ _ _ _ _ _ _ _) using [subst_inv]
    · exact inv_zero hE hc hF
    · ipra_step [ih] with [hA, hAG, hGA] using
        [subst_same, subst_adjoint, subst_rightMap, subst_matId]
      exact inv_step hA hAG hGA ih
  have hpow := hk.andE₂.andE₂.andE₂
  have h1 := chain (same_of_sameBit hk.andE₁)
    (matAdd_congr (same_refl G N N) (matScale_congr hpow (same_refl (liftE A F E c N k) N N)))
  have h2 := same_of_sameBit hk.andE₂.andE₁
  exact .andI h1 (.andI h2 hpow)

#print axioms coded_hermitian_newton_iterate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedHermitianLift
