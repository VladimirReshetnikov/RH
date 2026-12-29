import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.SubstCommand

/-! # Bounded descent by equal steps in a prime interval

Removing blocks of length d from a prime total m leaves a positive
remainder whenever 1 < d < m. A smaller block length permits a restart
at m. Weighting the length by m+1 pays for the whole restart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeQuotientDescent

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m d q q' s : PTm n}

def progress (m d q : PTm n) := dvd d (monus m q)
def fuel (m d q : PTm n) := succ m * d + q

ipra_subst progress [dvd,rem,subst_ap2,PTm.subst_monus]
ipra_subst fuel [PTm.subst_mul,PTm.subst_add]

theorem initial (m d : PTm n) : Γ ⊢[PRAAx] progress m d m :=
  dvd_congr (monus_self m).eqSymm (rem_zero d)

theorem advance (hp : Γ ⊢[PRAAx] prime m) (hd : Γ ⊢[PRAAx] le two d)
    (small : Γ ⊢[PRAAx] lt d m) (bound : Γ ⊢[PRAAx] le q m)
    (step : Γ ⊢[PRAAx] q' + d ≐ q) (old : Γ ⊢[PRAAx] progress m d q) :
    Γ ⊢[PRAAx] le one q' ⋏ progress m d q' := by
  have gap := (eq_add_of_le bound).eqTrans
    ((congrAdd step.eqSymm (.eqRefl (monus m q))).eqTrans (add_assoc _ _ _))
  have next := dvd_congr (Common.monus_of_eq gap).eqSymm (dvd_add_all (dvd_refl d) old)
  refine .andI ?_ next
  ipra_rcases zero_or_succ q' as z | pos with [hp,hd,small,next]
  · have whole := dvd_congr (monus_eq_of_right_zero z) next
    exact .botE _ ((Common.ne_of_lt small).impE (prime_eq_of_dvd hp hd whole))
  exact Common.one_le_of_pos pos

theorem fuel_remove (m : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (step : Γ ⊢[PRAAx] q' + d ≐ q) :
    Γ ⊢[PRAAx] lt (fuel m d q') (fuel m d q) :=
  Order.add_lt_add_left (succ m * d) (le_congr (succ_eq_add_one q').eqSymm step (add_le_add_left q' hd))

theorem fuel_restart (m q : PTm n) (smaller : Γ ⊢[PRAAx] lt s d) :
    Γ ⊢[PRAAx] lt (fuel m s m) (fuel m d q) := by
  have carry := (mul_succ (Γ := Γ) (succ m) s).eqTrans (add_succ _ _)
  exact le_trans (le_congr carry (.eqRefl _) (mul_le_mul_left (succ m) smaller))
    (le_add_right _ q)

theorem fuel_bound (hd : Γ ⊢[PRAAx] le d m) (hq : Γ ⊢[PRAAx] le q m) :
    Γ ⊢[PRAAx] le (fuel m d q) (fuel m m m) :=
  Common.add_le_add (mul_le_mul_left (succ m) hd) hq

#print axioms initial
#print axioms advance
#print axioms fuel_remove
#print axioms fuel_restart
#print axioms fuel_bound

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeQuotientDescent
