import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootCompatibility
import IPRADerivations.Algebra.QuadraticMatrixMod
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.DiophantineNumberTheory.SplitNegativeNorm

/-! # Compatibility of split norm witnesses

Every step after index k preserves the iterate modulo T^k. Hence when
p divides T, all higher precision witnesses reduce to the same unit
modulo p^k, including at k = 0.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SplitNegativeNorm

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open SignedEuclidean (remainder_neg_nat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compatible (T p k l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] dvd p T) (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] QBody.congr (unit T p l) (unit T p k) (pw p k) := by
  let M := pw p k
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have e : Γ ⊢[PRAAx] rem (iterate T l) (pw T k) ≐ rem (iterate T k) (pw T k) := by
    refine AnalyticNumberTheory.ModularArithmetic.stable_of_consecutive _ T k l ?_ hkl
    exact consecutive
  have r : Γ ⊢[PRAAx] rem (rem (iterate T l) (pw p l)) M ≐ rem (rem (iterate T k) M) M :=
    (rem_rem_of_dvd (Common.pw_dvd_of_le p hkl)).eqTrans
      ((rem_congr_of_dvd (Common.pw_dvd_of_dvd k ht) e).eqTrans (rem_rem_of_dvd (dvd_refl M)).eqSymm)
  exact .andI (.eqRefl _) ((remainder_neg_nat M _ hm).eqTrans
    ((rem_of_eq (congrMonus (.eqRefl M) r)).eqTrans (remainder_neg_nat M _ hm).eqSymm))

#print axioms compatible

end LeanProofs.IPRA.DiophantineNumberTheory.SplitNegativeNorm
