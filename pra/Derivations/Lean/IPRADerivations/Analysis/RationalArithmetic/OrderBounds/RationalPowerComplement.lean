import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquareMajorant

/-! # Cleared powers of a complementary fraction

The split b = a + c identifies 1−a/b with c/b without reducing
the denominator. The absolute value of its Nth power is exact. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPowerComplement

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open RationalArgmin (rationalEq)
open RationalArithmetic (represents)
open RationalDivision (subtract)
open RationalGaussianEmbedding (scalarOne)
open RationalRepresentations (represents_add represents_negative scalar_congr)
open RationalScalarPowerGaussianEmbedding (power rational_power_representation)
open private same_fraction from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

variable {n : ℕ} {Γ : List (Fm PTm n)} {z a b c : PTm n}

theorem complement (rep : Γ ⊢[PRAAx] represents z (ZT.ofNat a) b)
    (split : Γ ⊢[PRAAx] b ≐ a+c) :
    Γ ⊢[PRAAx] represents (subtract scalarOne z) (ZT.ofNat c) b := by
  refine scalar_congr (.eqRefl _) ?_ (one_mul b) (represents_add _ _ _ _ _ _
    (fraction_represents one one (le_refl one)) (represents_negative _ _ _ rep))
  ipra_lc natEq split

theorem absolute (hb : Γ ⊢[PRAAx] le one b) (rep : Γ ⊢[PRAAx] represents z (ZT.ofNat a) b) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs z) (fraction a b) := by
  refine same_fraction hb ?_ (fraction_represents a b hb)
  exact scalar_congr (.eqRefl _) (ZT.derive (by
    simp only [ZT.toZ_ofNat,Q.sound (IntOrder.zabs_ofNat (Γ := Γ) a)]))
    (.eqRefl _) (scalar_abs_represents _ _ _ rep)

theorem absolute_power (N : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (rep : Γ ⊢[PRAAx] represents z (ZT.ofNat a) b) (split : Γ ⊢[PRAAx] b ≐ a+c) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (power (subtract scalarOne z) N)) (fraction (pw c N) (pw b N)) :=
  absolute (pw_one_le hb N) (rational_power_representation _ _ _ N (complement rep split))

#print axioms complement
#print axioms absolute
#print axioms absolute_power

end LeanProofs.IPRA.Analysis.RationalPowerComplement
