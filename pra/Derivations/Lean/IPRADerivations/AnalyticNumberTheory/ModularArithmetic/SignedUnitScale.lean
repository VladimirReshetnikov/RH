import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerReductionProduct
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # Removing a unit factor in a signed congruence

The inverse identity uses the residue of one, so it also applies
when the modulus is one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul dvd_zabs_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m b : PTm n} {x : ZT n}

theorem inverse_unit_scale {a : PTm n} {y : ZT n}
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] gcd b m ≐ one)
    (h : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat a * y - ZT.ofNat b * x))) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat a * (ZT.ofNat (inverseResidue b m) * y) - x)) := by
  have pos := Common.pos_of_one_le hm
  have corr := weighted_congruence x (inverse_residue_mul b m pos hb)
  refine dvd_congr (zabs_congr ?_)
    (dvd_zabs_add pos (dvd_signed_mul m _ (ZT.ofNat (inverseResidue b m)) hm h) corr)
  ipra_lc

theorem remove_unit_scale
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] gcd b m ≐ one)
    (h : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat b * x))) :
    Γ ⊢[PRAAx] dvd m (zabs x) :=
  DiophantineNumberTheory.Coprime.gauss (Common.pos_of_one_le hm) (Gcd.coprime_symm hb)
    (dvd_congr (zabs_scale b x) h)

#print axioms inverse_unit_scale
#print axioms remove_unit_scale

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
