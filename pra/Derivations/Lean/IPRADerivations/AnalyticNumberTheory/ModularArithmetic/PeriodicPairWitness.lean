import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModularPairSelection
import IPRADerivations.Foundations.PeriodicSumLabel

/-! # Detecting nonzero values from a table with one extra row

A common additive label on the first M rows extends to natural inputs
with period M. The last pair therefore determines its value at the
original index, including for indices outside the table. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses (appended_pair)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd map_rem)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} (B L V : PTm 2) (op : PTm 3)
variable {M a b c y z w p k : PTm n}

theorem periodic_pair_value (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (period : Γ ⊢[PRAAx] inst2 V M w ≐ inst2 V zero w)
    (row : Γ ⊢[PRAAx] pairTable B L V M z w y c) :
    Γ ⊢[PRAAx] inst2 V c w ≐ y := by
  unfold pairTable at row
  ipra_rcases row as ⟨cap,back,values,left,right⟩
  have eq := (appended_pair cap back values).andE₂
  exact (map_rem V op w c law period).eqTrans
    ((congrInst2 V right.eqSymm (.eqRefl w)).eqTrans (eq.eqSymm.eqTrans left))

theorem periodic_pair_detect (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (period : Γ ⊢[PRAAx] inst2 V M w ≐ inst2 V zero w)
    (row : Γ ⊢[PRAAx] pairTable B L V M z w y c)
    (miss : Γ ⊢[PRAAx] neg (y ≐ inst2 V zero w)) :
    Γ ⊢[PRAAx] neg (inst2 V c w ≐ inst2 V zero w) :=
  .impI (miss.wk.impE ((periodic_pair_value B L V op law period row).eqSymm.wk.eqTrans .hyp0))

theorem matching_label (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (unit : Γ ⊢[PRAAx] neg (dvd p a)) (off : Γ ⊢[PRAAx] dvd (pw p k) b)
    (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (period : Γ ⊢[PRAAx] inst2 V (pw p k) w ≐ inst2 V zero w)
    (tables : Γ ⊢[PRAAx] matchingTables B L V (pw p k) z w y a b c) :
    Γ ⊢[PRAAx] inst2 V c w ≐ y :=
  (map_rem V op w c law period).eqTrans
    (selected_prime_power_value B L V hp hk unit off tables).eqSymm

#print axioms periodic_pair_value
#print axioms periodic_pair_detect
#print axioms matching_label

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
