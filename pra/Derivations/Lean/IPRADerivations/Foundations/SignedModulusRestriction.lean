import IPRADerivations.DiophantineNumberTheory.SignedRemainderRestriction
import IPRADerivations.Foundations.SignedActionCongruence

/-! # Restriction of a signed column congruence to a divisor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder rem_remainder_of_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_of_dvd {a b : ZT n} {K d : PTm n}
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] dvd d K)
    (h : Γ ⊢[PRAAx] remainder a K ≐ remainder b K) :
    Γ ⊢[PRAAx] remainder a d ≐ remainder b d :=
  (rem_remainder_of_dvd a hk hd hv).eqSymm.eqTrans
    ((rem_of_eq h).eqTrans (rem_remainder_of_dvd b hk hd hv))

theorem sameMod_of_dvd {f g : ZB} {N x y K d : PTm n}
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] dvd d K)
    (h : Γ ⊢[PRAAx] sameMod f g N x y K) :
    Γ ⊢[PRAAx] sameMod f g N x y d :=
  .allImpI (residue_of_dvd (Order.shift_one_le hk).wk (Order.shift_one_le hd).wk
    (Gcd.shift_dvd hv).wk h.allImpOpen)

#print axioms residue_of_dvd
#print axioms sameMod_of_dvd

end LeanProofs.IPRA.ZB
