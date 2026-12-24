import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueMasks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueReflection

/-! # Restricting a signed array to the units

Keep the original signed values on units and set the other entries to
zero. The two endpoint values used in a parity test are preserved. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open ResidueMasks (unitMask subst_unitMask)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i : PTm n}

def unitPart (y : ZB) : ZB :=
  ZB.bundle (k := 1) (ZT.ofNat (unitMask (var 1) (var 0)) * y.val (var 0) (var 2))

theorem unit_part_at (y : ZB) (N z i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((unitPart y).val i (pairT N z))
      (ZT.ofNat (eqb (gcd i N) one) * y.val i z) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 1)
    (ZT.ofNat (unitMask (var 1) (var 0)) * y.val (var 0) (var 2)) i ![N,z]
  rw [ZT.subst_mul,ZT.subst_ofNat,subst_unitMask,ZB.subst_val] at h
  exact h

theorem unit_part_off (y : ZB) (z : PTm n) (off : Γ ⊢[PRAAx] neg (gcd i N ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq ((unitPart y).val i (pairT N z)) (ZT.ofNat zero) := by
  ipra_lc ZT.toZ_eq (unit_part_at (Γ := Γ) y N z i) + ZT.toZ Γ (y.val i z) * natEq (eqb_of_ne off)

theorem unit_part_supported (y : ZB) (N z : PTm n) :
    Γ ⊢[PRAAx] supported (unitPart y) N (pairT N z) := by
  unfold supported
  ipra_enter [_hi,off] using [subst_pairT,↓Gcd.subst_gcd]
  exact unit_part_off y _ off

theorem unmask (y : ZB) (z : PTm n) (ui : Γ ⊢[PRAAx] gcd i N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq ((unitPart y).val i (pairT N z)) (y.val i z) := by
  ipra_lc ZT.toZ_eq (unit_part_at (Γ := Γ) y N z i) + ZT.toZ Γ (y.val i z) * natEq (eqb_of_eq ui)

theorem unmask_one (y : ZB) (z : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] ZT.eq ((unitPart y).val one (pairT N z)) (y.val one z) :=
  unmask y z (Gcd.coprime_of_rem_one (Euler.rem_small hn hn))

theorem unmask_minus_one (y : ZB) (z : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] ZT.eq ((unitPart y).val (monus N one) (pairT N z)) (y.val (monus N one) z) :=
  unmask y z (ModularArithmetic.minus_one_unit N (Common.pos_of_two_le hn))

#print axioms unit_part_at
#print axioms unit_part_off
#print axioms unit_part_supported
#print axioms unmask
#print axioms unmask_one
#print axioms unmask_minus_one

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
