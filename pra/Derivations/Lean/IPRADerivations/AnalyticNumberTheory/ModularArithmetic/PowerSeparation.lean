import IPRADerivations.Combinatorics.BellTouchard
import IPRADerivations.Combinatorics.StirlingInclusion
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! # Distinguishing power functions modulo a prime

For m < k the k-th finite differences of x^k and x^m at zero
are k! and 0. If k < p they cannot be congruent modulo p.
The two parity sums in Stirling inclusion-exclusion keep the
calculation in natural numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Stirling (stir stir_above)
open LeanProofs.IPRA.Combinatorics.StirlingInclusion (stirling_ie)
open LeanProofs.IPRA.Combinatorics.BellTouchard (stir_diag not_dvd_fact)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2 sum_congr_mod)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stirling_power_congr (p L k m : PTm n)
    (pos : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hL : Γ ⊢[PRAAx] lt L p)
    (eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      rem (pw (var 0) (Syn.shift k)) (Syn.shift p) ≐ rem (pw (var 0) (Syn.shift m)) (Syn.shift p))) :
    Γ ⊢[PRAAx] rem (fact L * stir k L) p ≐ rem (fact L * stir m L) p := by
  refine rem_of_balanced_add pos (stirling_ie k L) (stirling_ie m L)
    (sum_congr_mod _ _ pos ?_) (sum_congr_mod _ _ pos ?_)
  · ipra_enter [hi] with [hL,pos] using [pairT]
    have row := eq.allOpen.wk.impE (le_trans hi hL)
    exact (congrAp2 remF (Combinatorics.StirlingInclusion.oB_at _ _ _) (.eqRefl _)).eqTrans
      ((rem_mul_congr2 pos (.eqRefl _) (rem_mul_congr2 pos (.eqRefl _) row)).eqTrans
        (congrAp2 remF (Combinatorics.StirlingInclusion.oB_at _ _ _).eqSymm (.eqRefl _)))
  · ipra_enter [hi] with [hL,pos] using [pairT]
    have row := eq.allOpen.wk.impE (le_trans hi hL)
    exact (congrAp2 remF (Combinatorics.StirlingInclusion.eB_at _ _ _) (.eqRefl _)).eqTrans
      ((rem_mul_congr2 pos (.eqRefl _) (rem_mul_congr2 pos (.eqRefl _) row)).eqTrans
        (congrAp2 remF (Combinatorics.StirlingInclusion.eB_at _ _ _).eqSymm (.eqRefl _)))

theorem power_separation_of_lt (p k m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] lt m k)
    (eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      rem (pw (var 0) (Syn.shift k)) (Syn.shift p) ≐ rem (pw (var 0) (Syn.shift m)) (Syn.shift p))) :
    Γ ⊢[PRAAx] le p k := by
  refine .orE (lt_or_le k p) ?_ .hyp0
  ipra_branch h with [hp,hk,eq]
  have diff := stirling_power_congr p k k m (Common.pos_of_two_le hp.andE₁) h eq
  have diag : (lt k p :: Γ) ⊢[PRAAx] fact k * stir k k ≐ fact k :=
    (congrMul (.eqRefl _) (stir_diag k)).eqTrans ((mul_comm _ _).eqTrans (one_mul _))
  have off := (congrMul (.eqRefl (fact k)) (stir_above hk)).eqTrans (mul_zero _)
  refine .botE _ ((not_dvd_fact hp k h).impE ?_)
  exact (congrAp2 remF diag.eqSymm (.eqRefl _)).eqTrans
    (diff.eqTrans ((congrAp2 remF off (.eqRefl _)).eqTrans (rem_zero _)))

theorem power_separation (p k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le two k)
    (eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      rem (pw (var 0) (Syn.shift k)) (Syn.shift p) ≐ rem (var 0) (Syn.shift p))) :
    Γ ⊢[PRAAx] le p k := by
  refine power_separation_of_lt p k one hp hk ?_
  ipra_enter [hi] using [pw]
  exact (eq.allOpen.wk.impE hi).eqTrans (congrAp2 remF (pw_one _).eqSymm (.eqRefl _))

#print axioms stirling_power_congr
#print axioms power_separation_of_lt
#print axioms power_separation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
