import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveQuarter
import IPRADerivations.DiophantineNumberTheory.GaussProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse

/-! # Bounded discrete logarithms modulo an internal prime

Index the nonzero residues by their predecessors. The first p−1
powers of the primitive seed act as a permutation of this interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.FiniteInjectionInverse
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (boundedRange)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussProduct (cancel_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem separated {p i j : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j (pred p)) (ij : Γ ⊢[PRAAx] lt i j)
    (eq : Γ ⊢[PRAAx] rem (pw (primitiveSeed p) i) p ≐ rem (pw (primitiveSeed p) j) p) :
    Γ ⊢[PRAAx] Fm.bot := by
  let g := primitiveSeed p
  let d := monus j i
  have test := (primitive_seed p hp).andE₂
  ipra_specialize test at d as row using [pw,rem]
  have small := lt_congr (.eqRefl _) (congrPred (pw_one p).eqSymm)
    (lt_of_le_of_lt (Common.monus_le_self j i) hj)
  have pos := Common.one_le_monus_of_lt i j ij
  have ne : Γ ⊢[PRAAx] neg (d ≐ zero) :=
    .impI (lt_irrefl zero _ (le_congr (.eqRefl _) Prf.hyp0 pos.wk))
  refine ((row.impE small).impE ne).impE ?_
  have unit := prime_not_dvd_power p g i hp (primitive_seed_unit p hp).andE₂
  have split := (pw_add g i d).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le (le_of_lt ij)).eqSymm (.eqRefl _))
  refine .eqTrans (cancel_unit hp.andE₁ (Euler.cop_comm' hp.andE₁ (gcd_prime hp unit)) ?_)
    (Euler.rem_small hp.andE₁ (j := one) hp.andE₁)
  exact (congrAp2 remF split (.eqRefl _)).eqTrans
    (eq.eqSymm.eqTrans (congrAp2 remF (Common.mul_one_right _).eqSymm (.eqRefl _)))

theorem primitive_index_unique {p i j : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (pred p)) (hj : Γ ⊢[PRAAx] lt j (pred p))
    (eq : Γ ⊢[PRAAx] rem (pw (primitiveSeed p) i) p ≐ rem (pw (primitiveSeed p) j) p) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine le_antisymm ?_ ?_
  · exact .orE (lt_or_le j i) (.botE _ (separated hp.wk hi.wk Prf.hyp0 eq.eqSymm.wk)) Prf.hyp0
  · exact .orE (lt_or_le i j) (.botE _ (separated hp.wk hj.wk Prf.hyp0 eq.wk)) Prf.hyp0

private def powerIndex : PTm 2 := pred (rem (pw (primitiveSeed (var 1)) (var 0)) (var 1))

private theorem index_at (i p : PTm n) :
    inst2 powerIndex i p = pred (rem (pw (primitiveSeed p) i) p) := by
  simp [inst2,powerIndex,pw,rem]

private theorem unit_index {x p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] neg (dvd p x)) :
    Γ ⊢[PRAAx] lt (pred (rem x p)) (pred p) := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero hx)
  have split := prime_eq_succ_pred hp
  exact Common.le_of_lt_succ (lt_congr pos split (Combinatorics.LegendreDigits.dm split x).andE₂)

private theorem power_range (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] boundedRange powerIndex (pred p) p := by
  unfold boundedRange
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_inst2]
  rw [index_at]
  exact unit_index hp (prime_not_dvd_power _ _ _ hp (primitive_seed_unit _ hp).andE₂)

private theorem recover_residue {p x y : PTm n} (hx : Γ ⊢[PRAAx] neg (dvd p x))
    (hy : Γ ⊢[PRAAx] neg (dvd p y)) (eq : Γ ⊢[PRAAx] pred (rem x p) ≐ pred (rem y p)) :
    Γ ⊢[PRAAx] rem x p ≐ rem y p :=
  (Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero hx)).eqTrans
    ((congrSucc eq).eqTrans (Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero hy)).eqSymm)

open private distinctRow subst_preimage from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse

private theorem power_injective (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] injective powerIndex (pred p) p := by
  unfold injective
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_distinctRow]
  unfold distinctRow
  ipra_enter [hj,eq] with [hp,hi] using [Fermat.subst_prime,subst_inst2,index_at,subst_primitiveSeed,pw,rem]
  have unit := (primitive_seed_unit _ hp).andE₂
  exact primitive_index_unique hp hi hj (recover_residue
    (prime_not_dvd_power _ _ _ hp unit) (prime_not_dvd_power _ _ _ hp unit) eq)

/-- A bounded search on powers, with a specified value on all units. -/
def primitiveLog (p x : PTm n) := preimage powerIndex (pred p) p (pred (rem x p))

ipra_subst primitiveLog [subst_preimage,rem]

theorem primitive_log (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] neg (dvd p x)) :
    let i := primitiveLog p x
    Γ ⊢[PRAAx] lt i (pred p) ⋏ rem (pw (primitiveSeed p) i) p ≐ rem x p := by
  have h := preimage_spec powerIndex (pred p) p _ (power_range p hp) (power_injective p hp)
    (unit_index hp hx)
  have eq := h.andE₂
  rw [index_at] at eq
  exact .andI h.andE₁ (recover_residue (prime_not_dvd_power _ _ _ hp (primitive_seed_unit p hp).andE₂) hx eq)

#print axioms primitive_index_unique
#print axioms primitive_log

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
