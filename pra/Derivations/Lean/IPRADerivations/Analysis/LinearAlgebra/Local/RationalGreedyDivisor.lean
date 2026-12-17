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
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalGreedySubspaceSelection (greedyBasis greedyRank subst_greedyBasis subst_greedyRank)
open RationalGraphColumns (divisor divisor_dvd divisor_pos divisor_val subst_divisor)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalScaleValuation (val_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} (U : PTm 2) (R G L N m k y : PTm n) (a : PTm (n+1))

def allBudgets :=
  Fm.all (prime (var 0) ⟶ localBudget U (var 0) (Syn.shift R) (Syn.shift L)
    (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) a)

def covers (a : PTm (n+1)) (D : PTm n) := Fm.all (prime (var 0) ⟶ le a (val (var 0) (Syn.shift D)))

def costsAt (W L r : PTm n) (a : PTm (n+1)) :=
  Fm.all (prime (var 0) ⟶ le (clearCost (var 0) (Syn.shift W) (Syn.shift L) (Syn.shift r)) a)

def valuesAt (d : PTm n) (a : PTm (n+1)) :=
  Fm.all (prime (var 0) ⟶ le (val (var 0) (Syn.shift d)) a)

theorem allBudgets_at {U : PTm 2} {R L N m k y p : PTm n} {a : PTm (n+1)}
    (hp : Γ ⊢[PRAAx] prime p) (tests : Γ ⊢[PRAAx] allBudgets U R L N m k y a) :
    Γ ⊢[PRAAx] localBudget U p R L N m k y (Syn.subst (Syn.inst p) a) := by
  ipra_elim tests at p with [hp] using [allBudgets,subst_prime,subst_localBudget]

theorem greedy_costs (j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] allBudgets U R L N m k y a) :
    let B := greedyBasis U G N m k y j
    let r := greedyRank U G N m k y j
    Γ ⊢[PRAAx] costsAt (matMul R B L m r) L r (Syn.shift j * a) := by
  dsimp only [costsAt]
  ipra_enter [hp] with [sym,piv,hN] using [subst_symmetric,subst_positivePivots,
    subst_matMul,subst_greedyBasis,subst_greedyRank,subst_clearCost]
  exact (greedy_cost U _ _ _ _ _ _ _ _ _ (Syn.shift j) hp sym piv hN
    (tests.allOpen.wk.impE hp)).andE₂

theorem power_values (W L r P j : PTm n)
    (costs : Γ ⊢[PRAAx] costsAt W L r (Syn.shift j * a)) :
    Γ ⊢[PRAAx] valuesAt (pw (divisor W L r) P) (Syn.shift P * Syn.shift j * a) := by
  unfold valuesAt
  ipra_enter [hp] using [subst_val,subst_divisor]
  have e := val_power _ _ (Syn.shift P) hp
    (divisor_pos (Syn.shift W) (Syn.shift L) (Syn.shift r))
  exact le_congr (e.eqTrans (congrMul (.eqRefl _) (divisor_val _ _ _ hp))).eqSymm
    (mul_assoc _ _ _).eqSymm (mul_le_mul_left _ (costs.allOpen.wk.impE hp))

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
  have cost := greedy_costs U R G L N m k y a j sym piv hN tests
  ipra_enter [hp] with [hD] using [subst_val]
  have step := cost.allOpen.wk.impE hp
  simp only [Syn.shift,subst_matMul] at step
  exact le_trans step
    (le_congr (.eqRefl _) (val_power _ _ _ hp hD).eqSymm
      (mul_le_mul_left _ (cover.allOpen.wk.impE hp)))

#print axioms allBudgets_at
#print axioms power_values
#print axioms greedy_divisor

end LeanProofs.IPRA.Analysis.RationalLocalClearing
