import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitTranslation

/-! # Composition of multiplicative translations of signed arrays

Nested translations multiply their parameters modulo N. If the array
is supported on units, every nonunit multiplier gives the zero array. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pull_comp (y : ZB) (x r p i : PTm n) {N : PTm n} (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] ZT.eq ((pull (pull y)).val i (params N p (params N r x)))
      ((pull y).val i (params N (rem (p*r) N) x)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (pull_at _ _ _ _ _),ZT.toZ_eq (pull_at _ _ _ _ _),
    ZT.toZ_eq (pull_at _ _ _ _ _)]
  refine ZB.toZ_val_congr y ?_ (.eqRefl x)
  refine (Euler.rem_mul_rem hn r (p*i)).eqTrans (.eqTrans (rem_of_eq ?_)
    (Division.rem_mul_congr_all (Euler.rem_rem hn (p*r)).eqSymm (.eqRefl (rem i N))))
  ipra_ring

theorem nonunit_pull (y : ZB) (x i : PTm n) {N r : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (h : Γ ⊢[PRAAx] supported y N x)
    (off : Γ ⊢[PRAAx] neg (gcd r N ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq ((pull y).val i (params N r x)) (ZT.ofNat zero) := by
  have bad : Γ ⊢[PRAAx] neg (gcd (rem (r*i) N) N ≐ one) :=
    .impI (off.wk.impE (Gcd.coprime_divisors (Euler.cop_of_rem hn.wk .hyp0)
      (dvd_of_multiple (.eqRefl (r*i))) (dvd_refl N)))
  ipra_zlc pull_at (Γ := Γ) y N r x i + off_units y x h (Euler.rem_lt hn (r*i)) bad

theorem pull_one (y : ZB) (x : PTm n) {N i : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq ((pull y).val i (params N one x)) (y.val i x) := by
  apply ZT.derive
  rw [ZT.toZ_eq (pull_at _ _ _ _ _)]
  exact ZB.toZ_val_congr y ((rem_of_eq (one_mul i)).eqTrans (Euler.rem_small hn hi)) (.eqRefl x)

#print axioms pull_comp
#print axioms nonunit_pull
#print axioms pull_one

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
