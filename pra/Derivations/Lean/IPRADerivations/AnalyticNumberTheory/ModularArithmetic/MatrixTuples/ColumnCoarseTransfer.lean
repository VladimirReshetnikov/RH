import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSampleTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnLatticeTransfer

/-! # Transferring a trace estimate to another list of samples

The cell estimate needs finer precision than the coarse trace.
We give both transfers one common tolerance on the input weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle (sampleChanges subst_sampleChanges subst_coarseIntegral)
open Primes (prime)
open RationalFiniteSum (near subst_near)
open LeanProofs.IPRA.PowerTactics (pt_mul_le_mul_right_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K W H V : PTm 2}
  {q p d f l s X Y j r t a L N y w z u T D : PTm n}

theorem coarseComparison.replace (hp : Γ ⊢[PRAAx] prime q) (ht : Γ ⊢[PRAAx] le one T)
    (leq : Γ ⊢[PRAAx] le (two*T) D)
    (old : Γ ⊢[PRAAx] coarseComparison K W q p d f l s X Y j r t N y w (two*T))
    (h : Γ ⊢[PRAAx] sampleChanges K W H V q a d N y w z u (succ N * D)) :
    Γ ⊢[PRAAx] coarseComparison H V q p d f l s X Y j r t N z u T := by
  unfold coarseComparison
  ipra_enter [hb] with [hp,ht,leq,old,h] using [Fermat.subst_prime,subst_sampleChanges,
    subst_coarseComparison,subst_near,subst_fixedTrace,subst_coarseIntegral,subst_tupleDual]
  have hu := Common.one_le_two_mul _ ht
  exact near.join ht (coarseComparison.atIndex old hb)
    (near.weaken hu leq (sampleChanges.coarse _ hp (le_trans hu leq) h))

theorem cellPrecision_ge (q a d L T : PTm n) : Γ ⊢[PRAAx] le T (cellPrecision q a d L T) :=
  le_trans (pt_mul_le_mul_right_one T (Common.one_le_succ _))
    (pt_mul_le_mul_right_one _ (Common.one_le_succ _))

def comparisonPrecision (q a d L T : PTm n) := two * (two * cellPrecision q a d L (two*T))

ipra_subst comparisonPrecision [subst_cellPrecision]

theorem comparisonPrecision_ge (q a d L T : PTm n) :
    Γ ⊢[PRAAx] le (two*(two*T)) (comparisonPrecision q a d L T) :=
  mul_le_mul_left two (le_trans (cellPrecision_ge _ _ _ _ _)
    (pt_mul_le_mul_right_one _ Common.one_le_two))

#print axioms coarseComparison.replace
#print axioms cellPrecision_ge
#print axioms comparisonPrecision_ge

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
