import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Core.EvalTactics

/-!
# Iterating a two-generator spanning identity

If A W + B X = I and X commutes with W, then A^k W^k + Cₖ X = I
for the computed sequence C₀=0, Cₖ₊₁=A Cₖ W + B. This works without
any commutation assumption on the chosen coefficients A and B.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_zero_right
  zeroMat subst_zeroMat matMul_zero_left integralRect_zeroMat integralRect_matAdd)
open RationalCyclicAction (commutes subst_commutes commute_power power subst_power power_zero power_succ)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B C W X m : PTm n}

private def sandwich (A W X m : PTm n) := matMul (matMul A X m m m) W m m m
ipra_subst sandwich [subst_matMul]

private def init : PTm 1 := zeroMat (sndT (sndT (var 0))) (sndT (sndT (var 0)))

private def step : PTm 3 :=
  let a := fstT (var (n := 3) 2)
  let b := sndT (var (n := 3) 2)
  matAdd (sandwich (fstT a) (fstT b) (var 1) (sndT b)) (sndT a) (sndT b) (sndT b)

def series (A B W m k : PTm n) :=
  ap2 (rec2 init step) k (pairT (pairT A B) (pairT W m))
ipra_subst series

private theorem series_zero (A B W m : PTm n) : Γ ⊢[PRAAx] series A B W m zero ≐ zeroMat m m := by
  ipra_eval [series,init,subst_zeroMat]

private theorem series_succ (A B W m k : PTm n) :
    Γ ⊢[PRAAx] series A B W m (succ k) ≐ matAdd (sandwich A W (series A B W m k) m) B m m := by
  ipra_eval [series,step,subst_matAdd,subst_sandwich]

theorem series_integral (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (b : Γ ⊢[PRAAx] integralRect p B m m)
    (w : Γ ⊢[PRAAx] integralRect p W m m) :
    Γ ⊢[PRAAx] integralRect p (series A B W m k) m m := by
  ipra_binduct k using [subst_integralRect,subst_series]
  · ipra_rw [series_zero] using [subst_integralRect]
    exact integralRect_zeroMat _ _ _ hp
  · ipra_step [ih] with [hp,a,b,w] using [subst_prime,subst_integralRect,subst_series]
    ipra_rw [series_succ] using [subst_integralRect]
    exact integralRect_matAdd _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp
      (integralRect_matMul _ _ _ _ _ _ hp a ih) w) b

private theorem sandwich_power (A W m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (power A m (succ k)) (power W m (succ k)) m m m)
      (sandwich A W (matMul (power A m k) (power W m k) m m m) m) m m := by
  ipra_rw [power_succ,power_succ] using [subst_matEq,subst_matMul]
  have c : Γ ⊢[PRAAx] commutes W (power W m k) m := commute_power _ (matEq_refl _ _ _)
  exact matEq_trans (matMul_congr_right _ _ _ _ c)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matMul_congr_left _ _ _ _ (matMul_assoc _ _ _ _ _ _ _)))

private theorem sandwich_product (A C : PTm n) (c : Γ ⊢[PRAAx] commutes X W m) :
    Γ ⊢[PRAAx] matEq (matMul (sandwich A W C m) X m m m)
      (sandwich A W (matMul C X m m m) m) m m :=
  matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm c))
      (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
        (matMul_congr_left _ _ _ _ (matMul_assoc _ _ _ _ _ _ _))))

private theorem sandwich_sum (A W : PTm n) (e : Γ ⊢[PRAAx] matEq (matAdd B C m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matAdd (sandwich A W B m) (sandwich A W C m) m m) (matMul A W m m m) m m :=
  matEq_trans (matEq_symm (matMul_add_left _ _ _ _ _ _)) (matMul_congr_left _ _ _ _
    (matEq_trans (matEq_symm (matMul_add_right _ _ _ _ _ _))
      (matEq_trans (matMul_congr_right _ _ _ _ e) (matMul_id_right _ _ _))))

private def iterated (A B W X m k : PTm n) :=
  matEq (matAdd (matMul (power A m k) (power W m k) m m m)
    (matMul (series A B W m k) X m m m) m m) (identityMat m) m m
ipra_subst iterated [subst_matEq,subst_matAdd,subst_matMul,subst_power,subst_series,subst_identityMat]

private theorem advance {k : PTm n} (c : Γ ⊢[PRAAx] commutes X W m)
    (e : Γ ⊢[PRAAx] matEq (identityMat m) (matAdd (matMul A W m m m) (matMul B X m m m) m m) m m)
    (ih : Γ ⊢[PRAAx] iterated A B W X m k) : Γ ⊢[PRAAx] iterated A B W X m (succ k) := by
  unfold iterated
  ipra_rw [series_succ] using [subst_matEq,subst_matAdd,subst_matMul]
  refine matEq_trans (matAdd_congr_matEq (sandwich_power _ _ _ _)
    (matEq_trans (matMul_add_left _ _ _ _ _ _)
      (matAdd_congr_matEq (sandwich_product _ _ c) (matEq_refl _ _ _)))) ?_
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _))
    (matEq_trans (matAdd_congr_matEq (sandwich_sum _ _ ih) (matEq_refl _ _ _)) (matEq_symm e))

theorem iterate_span (k : PTm n) (c : Γ ⊢[PRAAx] commutes X W m)
    (e : Γ ⊢[PRAAx] matEq (identityMat m) (matAdd (matMul A W m m m) (matMul B X m m m) m m) m m) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul (power A m k) (power W m k) m m m)
      (matMul (series A B W m k) X m m m) m m) (identityMat m) m m := by
  suffices Γ ⊢[PRAAx] iterated A B W X m k by exact this
  ipra_binduct k using [subst_iterated]
  · unfold iterated
    ipra_rw [power_zero,power_zero,series_zero] using [subst_matEq,subst_matAdd,subst_matMul]
    exact matEq_trans (matAdd_congr_matEq (matMul_id_left _ _ _) (matMul_zero_left _ _ _ _))
      (matAdd_zero_right _ _ _)
  · ipra_step [ih] with [c,e] using [subst_iterated,subst_commutes,subst_matEq,subst_matAdd,
      subst_matMul,subst_identityMat]
    exact advance c e ih

#print axioms series_integral
#print axioms iterate_span

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
