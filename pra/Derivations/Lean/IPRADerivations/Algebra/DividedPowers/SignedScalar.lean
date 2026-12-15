import IPRADerivations.Algebra.DividedPowers.FixedCoefficient
import IPRADerivations.Algebra.DividedPowers.ConstantPowerTest

/-! # Interpret an integer pair in a modular coefficient algebra

The two natural components need not be relatively prime or disjoint.
All arithmetic on the pairs precedes the choice of modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairPlus (a b : PTm n) :=
  pairT (fstT a + fstT b) (sndT a + sndT b)
ipra_subst pairPlus

def pairTimes (a b : PTm n) :=
  pairT (fstT a * fstT b + sndT a * sndT b) (fstT a * sndT b + sndT a * fstT b)
ipra_subst pairTimes

def pairFlip (a : PTm n) := pairT (sndT a) (fstT a)
ipra_subst pairFlip

def pairScale (m a : PTm n) := pairT (m * fstT a) (m * sndT a)
ipra_subst pairScale

variable [Coefficients]

def pairImage (q F R S a : PTm n) :=
  coeffScale q F (fstT a + pred q * sndT a) (coeffUnit q F R S)
omit [Coefficients] in
ipra_subst pairImage [subst_coeffScale,subst_coeffUnit]

theorem pair_image_congr (q F R S : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] pairImage q F R S a ≐ pairImage q F R S b := by
  ipra_rw [h] using [subst_pairImage]

theorem pair_image_nat (q F R S m : PTm n) :
    Γ ⊢[PRAAx] pairImage q F R S (pairT m zero) ≐ coeffScale q F m (coeffUnit q F R S) := by
  unfold pairImage
  ipra_rw [fst_pair,snd_pair,mul_zero,add_zero] using [subst_coeffScale]

variable [ModularCoefficients] (c : TableContext Γ)

omit [ModularCoefficients] in
theorem scalar_plus (m b : PTm n) :
    tableScalar c (m+b) = tableScalar c m + tableScalar c b :=
  (constant_table_congr c (scalar_add_vec _ _ _ _ _ (table_modulus_pos c))).trans
    (constant_table_add c _ _)

theorem scalar_times (a b : PTm n) :
    tableScalar c (a*b) = tableScalar c a * tableScalar c b :=
  (constant_table_congr c (scalar_unit_product c.q c.F c.R c.S a b c.hq c.hF c.hR).eqSymm).trans
    (constant_table_mul c _ _)

omit [ModularCoefficients] in
theorem pair_image_fixed (a : PTm n) : FixedCoefficient c (pairImage c.q c.F c.R c.S a) :=
  (FixedCoefficient.unit c).scale _

theorem pair_image_value (a b : PTm n) :
    constantTable c (pairImage c.q c.F c.R c.S (pairT a b)) =
      tableScalar c a - tableScalar c b := by
  have e : Γ ⊢[PRAAx] pairImage c.q c.F c.R c.S (pairT a b) ≐
      coeffScale c.q c.F (a + pred c.q * b) (coeffUnit c.q c.F c.R c.S) := by
    unfold pairImage
    ipra_rw [fst_pair,snd_pair] using [subst_coeffScale]
  refine (constant_table_congr c e).trans ?_
  change tableScalar c (a + pred c.q * b) = _
  rw [scalar_plus,scalar_times,table_scalar_neg_one]
  ring

theorem pair_image_difference (a : PTm n) :
    constantTable c (pairImage c.q c.F c.R c.S a) =
      tableScalar c (fstT a) - tableScalar c (sndT a) := by
  change tableScalar c (fstT a + pred c.q * sndT a) = _
  rw [scalar_plus,scalar_times,table_scalar_neg_one]
  ring

#print axioms pair_image_congr
#print axioms pair_image_nat
#print axioms scalar_plus
#print axioms scalar_times
#print axioms pair_image_fixed
#print axioms pair_image_value
#print axioms pair_image_difference

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
