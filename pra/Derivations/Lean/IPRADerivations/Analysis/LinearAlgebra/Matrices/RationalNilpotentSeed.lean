import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKrylov
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNonzeroBlockColumn

/-! # A nonzero kernel column on a nilpotent quotient

For a projection Q with QNQ = QN and nilpotent N, find the first j
with Q N^j = 0. If Q is nonzero, the preceding power gives a nonzero
matrix fixed by Q and killed by QN. A single block column then gives
the same witness over the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalNilpotentSeed

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula leastAt leastAt_le leastAt_hit subst_pack)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matMul)
open RationalBlockKrylov (power_block)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_right)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalNonzeroBlockColumn (chosen subst_chosen chosen_nonzero chosen_block chosen_fixed chosen_killed)
open RationalOrthogonalBasis (matEqB formula_matEqB)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a Q N b m h : PTm n}

private def test : BFm 4 :=
  let b := var 3
  matEqB (matMul (var 1) (power (var 2) b (var 0)) b b b) (zeroMat b b) b b

def stop (Q N b : PTm n) := leastAt test (succ b) ![Q,N,b]

theorem subst_stop {k : ℕ} (σ : Fin n → PTm k) (Q N b : PTm n) :
    Syn.subst σ (stop Q N b) = stop (Syn.subst σ Q) (Syn.subst σ N) (Syn.subst σ b) := by
  simp only [stop,leastAt,wit,Search.mu,subst_ap2,subst_pack,PTm.subst_succ]
  congr 2
  funext i
  fin_cases i <;> rfl

def lastImage (Q N b : PTm n) := matMul Q (power N b (pred (stop Q N b))) b b b
def seed (Q N m h : PTm n) := chosen (lastImage Q N (m*h)) m m h

ipra_subst lastImage [subst_matMul,subst_power,PTm.subst_pred,subst_stop]
ipra_subst seed [subst_chosen,subst_lastImage]

private theorem test_at (Q N b j : PTm n) :
    (formula test).subst (Fin.cons j ![Q,N,b]) =
      matEq (matMul Q (power N b j) b b b) (zeroMat b b) b b := by
  simp only [test,formula_matEqB,subst_matEq,subst_matMul,subst_power,subst_zeroMat,Syn.subst_var]
  rfl

theorem stop_hit (Q : PTm n) (nil : Γ ⊢[PRAAx] matEq (power N b b) (zeroMat b b) b b) :
    Γ ⊢[PRAAx] matEq (matMul Q (power N b (stop Q N b)) b b b) (zeroMat b b) b b := by
  have bound := leastAt_le (Γ := Γ) test (succ b) ![Q,N,b] (j := b) (by
    rw [test_at]
    exact matEq_trans (matMul_congr_right Q b b b nil) (matMul_zero_right _ _ _ _))
  rw [← test_at]
  exact leastAt_hit test (succ b) ![Q,N,b] (Common.lt_succ_of_le bound)

theorem stop_pos (live : Γ ⊢[PRAAx] neg (matEq Q (zeroMat b b) b b))
    (nil : Γ ⊢[PRAAx] matEq (power N b b) (zeroMat b b) b b) :
    Γ ⊢[PRAAx] stop Q N b ≐ succ (pred (stop Q N b)) := by
  have hit := stop_hit Q nil
  ipra_rcases zero_or_succ (stop Q N b) as z | pos with [hit,live]
  · ipra_rw [z,power_zero] at hit using [subst_matEq,subst_matMul,subst_power]
    exact .botE _ (live.impE (matEq_trans (matEq_symm (matMul_id_right _ _ _)) hit))
  exact pos

theorem last_nonzero (live : Γ ⊢[PRAAx] neg (matEq Q (zeroMat b b) b b))
    (nil : Γ ⊢[PRAAx] matEq (power N b b) (zeroMat b b) b b) :
    Γ ⊢[PRAAx] neg (matEq (lastImage Q N b) (zeroMat b b) b b) := by
  have early := Common.pred_lt (stop_pos live nil)
  ipra_enter [bad] with [early]
  have bound := leastAt_le (Γ := matEq (lastImage Q N b) (zeroMat b b) b b :: Γ)
    test (succ b) ![Q,N,b] (j := pred (stop Q N b))
    (by rw [test_at]; exact bad)
  exact le_lt_absurd _ bound early

theorem last_fixed (N : PTm n) (idem : Γ ⊢[PRAAx] idempotent Q b) :
    Γ ⊢[PRAAx] matEq (matMul Q (lastImage Q N b) b b b) (lastImage Q N b) b b :=
  matMul_replace_left _ b idem

theorem last_killed (live : Γ ⊢[PRAAx] neg (matEq Q (zeroMat b b) b b))
    (inv : Γ ⊢[PRAAx] matEq (matMul (matMul Q N b b b) Q b b b) (matMul Q N b b b) b b)
    (nil : Γ ⊢[PRAAx] matEq (power N b b) (zeroMat b b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (matMul Q N b b b) (lastImage Q N b) b b b) (zeroMat b b) b b := by
  have hit := stop_hit Q nil
  ipra_rw [stop_pos live nil,power_succ] at hit using [subst_matEq,subst_matMul,subst_power]
  let X := power N b (pred (stop Q N b))
  exact ipra_chain matEq_trans [matMul_replace_left X b inv,matMul_assoc Q N X b b b b,hit]

theorem seed_spec (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hq : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Q)
    (hn : Γ ⊢[PRAAx] isBlockAlgMat E a m m h N)
    (idem : Γ ⊢[PRAAx] idempotent Q (m*h))
    (live : Γ ⊢[PRAAx] neg (matEq Q (zeroMat (m*h) (m*h)) (m*h) (m*h)))
    (inv : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul (matMul Q N b b b) Q b b b) (matMul Q N b b b) b b)
    (nil : Γ ⊢[PRAAx] matEq (power N (m*h) (m*h)) (zeroMat (m*h) (m*h)) (m*h) (m*h)) :
    let b := m*h
    let u := seed Q N m h
    Γ ⊢[PRAAx] isBlockAlgMat E a m one h u ⋏ neg (matEq u (zeroMat b h) b h) ⋏
      matEq (matMul Q u b b h) u b h ⋏
      matEq (matMul (matMul Q N b b b) u b b h) (zeroMat b h) b h := by
  have nz := last_nonzero live nil
  have mem := isBlockAlgMat_matMul alg hq (power_block (pred (stop Q N (m*h))) alg hn)
  exact .andI (chosen_block alg mem nz) (.andI (chosen_nonzero nz)
    (.andI (chosen_fixed (last_fixed N idem)) (chosen_killed (last_killed live inv nil))))

#print axioms stop_hit
#print axioms stop_pos
#print axioms last_nonzero
#print axioms last_fixed
#print axioms last_killed
#print axioms seed_spec

end LeanProofs.IPRA.Analysis.RationalNilpotentSeed
