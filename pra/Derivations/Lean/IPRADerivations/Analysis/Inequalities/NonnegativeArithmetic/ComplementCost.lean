import IPRADerivations.Foundations.SignedFloor

/-! Cancel a common charge on a subset, leaving only its complement.
The signed version works even if the total charge exceeds the credit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ComplementCost

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {r v a b d : PTm n}

theorem split (hr : Γ ⊢[PRAAx] le r v) (ha : Γ ⊢[PRAAx] b + d ≐ a) :
    Γ ⊢[PRAAx] r*a + monus v r*d ≐ r*b + v*d := by
  ipra_lc -𝔞 r * natEq ha - 𝔞 d * natEq (eq_add_of_le hr)

theorem signed (hr : Γ ⊢[PRAAx] le r v) (ha : Γ ⊢[PRAAx] b + d ≐ a) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (r*a) - ZT.ofNat (v*d))
      (ZT.ofNat (r*b) - ZT.ofNat (monus v r*d)) := by
  apply ZT.derive
  have e := natEq (split hr ha)
  simp only [ZT.toZ_sub,ZT.toZ_ofNat]
  simp only [Q.mk_add,map_add] at e
  linear_combination e

#print axioms split
#print axioms signed

end LeanProofs.IPRA.Analysis.ComplementCost
