import IPRADerivations.Core.Integers

/-! # Equational reasoning with signed integer terms

`ZT.eq` compares the two cross sums. Reflexivity and symmetry act directly on
these sums. Transitivity uses the intermediate integer's evaluation in
`Groth (Q Γ)`, since the two cross sums need not share a middle term.
For natural terms both negative parts are zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.ZT

open LeanProofs.ConciseIPRA
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  .eqRefl (u.pos + u.neg)

theorem eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  h.eqSymm

theorem eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  derive ((toZ_eq h₁).trans (toZ_eq h₂))

theorem ofNat_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (ofNat a).eq (ofNat b) :=
  (add_zero a).eqTrans (h.eqTrans (add_zero b).eqSymm)

theorem ofNat_inj {a b : PTm n} (h : Γ ⊢[PRAAx] (ofNat a).eq (ofNat b)) :
    Γ ⊢[PRAAx] a ≐ b :=
  (add_zero a).eqSymm.eqTrans (h.eqTrans (add_zero b))

#print axioms eq_refl
#print axioms eq_symm
#print axioms eq_trans
#print axioms ofNat_congr
#print axioms ofNat_inj

end LeanProofs.IPRA.ZT
