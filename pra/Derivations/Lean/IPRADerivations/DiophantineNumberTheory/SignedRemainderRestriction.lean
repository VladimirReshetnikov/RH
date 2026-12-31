import IPRADerivations.DiophantineNumberTheory.SignedRemainders
import IPRADerivations.Core.Gcd

/-! # Restricting signed residues to a smaller modulus

For d dividing K the natural digit of a signed number modulo K
reduces to its natural digit modulo d. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_remainder_of_dvd (a : ZT n) {K d : PTm n}
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] dvd d K) :
    Γ ⊢[PRAAx] rem (remainder a K) d ≐ remainder a d := by
  refine ((same_residue d a (ZT.ofNat (remainder a K))
    (ZT.ofNat (quo K d) * quotient a K) hd ?_).eqTrans (remainder_nat d _ hd)).eqSymm
  ipra_lc ZT.toZ_eq (euclidean a K hk).andE₁ + ZT.toZ Γ (quotient a K) * natEq (factor_of_dvd hv)

theorem rem_remainder_mul (a : ZT n) (d m : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rem (remainder a (d*m)) m ≐ remainder a m :=
  rem_remainder_of_dvd a (Common.one_le_mul d m hd hm) hm (dvd_of_multiple (mul_comm d m))

#print axioms rem_remainder_of_dvd
#print axioms rem_remainder_mul

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
