import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedRealOrderTransport
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianNonnegativePowerUpper

/-! A named real majorant gives a nonnegative rational norm bound at an actual observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedPositiveMajorant

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedRealOrderTransport (precision upperSlack remove_upper_slack)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNonnegativePowerUpper (radius_real_represents)
open GaussianPositiveRealArithmetic (numerator)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper upper_congr)
open RationalRepresentedUpper (left right to_signed)
open PolynomialBisection (slack)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- A constant carries no residual observation error. The other name
retains exactly its own dyadic observation allowance. -/
theorem constant_lower_at (f : PR 2) (c x p : PTm n) (h : Γ ⊢[PRAAx] realOrder constantF f c x) :
    Γ ⊢[PRAAx] upper (fstT c) (fstT (ap2 f p x)) one (unit p) := by
  let s := fstT (ap2 f p x)
  let t := precision (fstT c) s (unit p) one
  have read := real_order_at constantF f c x t p h
  apply remove_upper_slack (fstT c) s one (unit p) one
  unfold upperSlack
  exact upper_congr (congrFst (constant_at t c)) (.eqRefl _) (by ipra_ring) (by ipra_ring) read

/-- The exact nonnegative real majorant at the requested clock is
max(0, Re q) plus the name's dyadic allowance. -/
def majorantNumerator (q p : PTm n) : PTm n :=
  numerator (fstT q)*unit p+denominatorOf (fstT q)

def majorantDenominator (q p : PTm n) : PTm n :=
  denominatorOf (fstT q)*unit p

theorem majorant_denominator_positive (q p : PTm n) : Γ ⊢[PRAAx] le one (majorantDenominator q p) :=
  positive_product _ _ (RationalArgmin.denominator_positive _) (unit_positive p)

private theorem cleared_majorant (A B q p : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] upper (fstT (radiusPoint A B)) (fstT q) one (unit p)) :
    Γ ⊢[PRAAx] le (A*majorantDenominator q p) (majorantNumerator q p*B) := by
  let s := fstT q
  let z := numeratorOf s
  let D := denominatorOf s
  let U := unit p
  let lhs := left (ZT.ofNat A) D U
  let rhs := right z B D one U
  have signed := to_signed (fstT (radiusPoint A B)) s (ZT.ofNat A) z B D one U
    (radius_real_represents A B hB) (RationalRepresentations.represents_self s) h
  have cmp := zle_toZ signed
  have clip := natEq (eq_add_of_le (Common.le_add_monus (Γ := Γ) z.pos z.neg))
  apply le_of_eq_add (d := slack lhs rhs+B*U*monus (z.neg+monus z.pos z.neg) z.pos)
  apply deriveNat
  simp only [left, right, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at cmp
  rw [toZ_def] at cmp
  dsimp only [majorantNumerator, majorantDenominator, numerator, lhs, rhs, slack, left, right, U, z, D, s]
    at clip cmp ⊢
  ipra_simps
  linear_combination -cmp + 𝔞 B*𝔞 (unit p)*clip

/-- Transfer a constant rational norm bound to the positive part of the
actual observed majorant, with one dyadic unit of slack. This also applies
when the sampled majorant's real coordinate is slightly negative. -/
theorem bounded_at (f : PR 2) (x z A B p : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B) (ho : Γ ⊢[PRAAx] realOrder constantF f (radiusPoint A B) x) :
    let q := ap2 f p x
    Γ ⊢[PRAAx] bounded z (majorantNumerator q p) (majorantDenominator q p) :=
  bounded_radius_mono _ _ _ _ _ hB (majorant_denominator_positive _ _)
    (cleared_majorant A B (ap2 f p x) p hB (constant_lower_at f (radiusPoint A B) x p ho)) hz

/-- A fixed positive multiplier belongs on the output radius, without
changing the observed majorant or either of its clocks. -/
theorem bounded_scaled_at (f : PR 2) (x z A B C p : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C)
    (hz : Γ ⊢[PRAAx] bounded z A B) (ho : Γ ⊢[PRAAx] realOrder constantF f (radiusPoint A (C*B)) x) :
    let q := ap2 f p x
    Γ ⊢[PRAAx] bounded z (C*majorantNumerator q p) (majorantDenominator q p) := by
  intro q
  have clear := cleared_majorant A (C*B) q p (positive_product _ _ hC hB)
    (constant_lower_at f (radiusPoint A (C*B)) x p ho)
  exact bounded_radius_mono _ _ _ _ _ hB (majorant_denominator_positive _ _)
    (le_congr (.eqRefl _) (by ipra_ring) clear) hz

#print axioms constant_lower_at
#print axioms bounded_at
#print axioms bounded_scaled_at

end LeanProofs.IPRA.Analysis.GaussianNamedPositiveMajorant
