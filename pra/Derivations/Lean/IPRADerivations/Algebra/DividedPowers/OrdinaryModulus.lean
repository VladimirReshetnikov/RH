import IPRADerivations.Algebra.DividedPowers.OrdinaryFinite
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # A fixed numeral equal to the modulus vanishes in ordinary jets -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem jet_modulus_num (j : ℕ) (h : Γ ⊢[PRAAx] num j ≐ c.q) :
    (j : Jet c) = 0 := by
  let b := atLength c one
  let G := initialJet b c.N (le_refl one)
  have pos := table_modulus_pos c
  have self : Γ ⊢[PRAAx] dvd c.q (num j) :=
    dvd_of_eq' (Common.pos_of_one_le pos) (h.eqTrans (Common.mul_one_right c.q).eqSymm)
  have eq : (j : Carrier b) = 0 := by
    rw [← table_scalar_num]
    exact (constant_table_congr b (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos self)).trans
      (constant_table_zero b)
  exact (map_natCast G j).symm.trans ((congrArg G eq).trans (map_zero G))

#print axioms jet_modulus_num

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
