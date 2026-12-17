import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGreedyClearing
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation

/-! # Simultaneous clearing along a greedy sequence

The blocks, the measuring map and the selection are fixed before a
prime is introduced. Only the local price can depend on that prime.
The determinant of the resulting graph basis divides the product of
one common multiplier per step. -/

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalGreedySubspaceSelection (greedyBasis greedyRank subst_greedyBasis subst_greedyRank)
open RationalGraphColumns (divisor divisor_dvd divisor_pos)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalScaleValuation (val_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} (U : PTm 2) (R G L N m k y : PTm n) (a : PTm (n+1))

def allBudgets :=
  Fm.all (prime (var 0) ⟶ localBudget U (var 0) (Syn.shift R) (Syn.shift L)
    (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) a)

def covers (a : PTm (n+1)) (D : PTm n) := Fm.all (prime (var 0) ⟶ le a (val (var 0) (Syn.shift D)))

theorem greedy_divisor (D j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (cover : Γ ⊢[PRAAx] covers a D)
    (tests : Γ ⊢[PRAAx] allBudgets U R L N m k y a) :
    let B := greedyBasis U G N m k y j
    let r := greedyRank U G N m k y j
    let d := divisor (matMul R B L m r) L r
    Γ ⊢[PRAAx] dvd d (pw D j) ⋏ le d (pw D j) := by
  intro B r d
  have hd := pw_one_le hD j
  suffices div : Γ ⊢[PRAAx] dvd d (pw D j) from
    .andI div (dvd_le' (Common.pos_of_one_le (divisor_pos _ _ _)) div (Common.pos_of_one_le hd))
  apply divisor_dvd _ _ _ _ hd
  dsimp only [B,r]
  ipra_enter [hp] with [sym,piv,hN,hD] using [subst_symmetric,subst_positivePivots,subst_val,
    subst_matMul,subst_greedyBasis,subst_greedyRank,subst_clearCost]
  have cost := greedy_cost U _ _ _ _ _ _ _ _ _ (Syn.shift j) hp sym piv hN
    (tests.allOpen.wk.impE hp)
  exact le_trans cost.andE₂
    (le_congr (.eqRefl _) (val_power _ _ _ hp hD).eqSymm
      (mul_le_mul_left _ (cover.allOpen.wk.impE hp)))

#print axioms greedy_divisor

end LeanProofs.IPRA.Analysis.RationalLocalClearing
