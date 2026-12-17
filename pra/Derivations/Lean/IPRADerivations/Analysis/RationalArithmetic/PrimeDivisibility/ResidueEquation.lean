import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation

/-!
# Prime-power residue equations and scale descent

Compare a prime-integral rational code with a bounded natural representative
modulo `p^d` via an integrality test and an equality of remainders, and cancel
shared prime-power factors in cleared congruences at reduced precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_multiply)
open RationalArithmetic (multiply multiply_guard add_guard subst_multiply)
open RationalAlgebra (multiply_associative multiply_congr multiply_add multiply_negative add_congr)
open RationalNormalForm (wellFormed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A prime-integral rational `y` and a natural scalar `z` match modulo `p^d`
whenever `z mod p^d = scalarResidue p d y`. -/
def residueEquation (p d y z : PTm n) :=
  integral p y ⋏ rem z (pw p d) ≐ scalarResidue p d y

ipra_subst residueEquation [subst_integral, subst_scalarResidue]

theorem agreement_of_equation {p d y z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] residueEquation p d y z) :
    Γ ⊢[PRAAx] agreesAt p d y (natCode z) := by
  have y₀ := scalar_residue p d y hp e.andE₁
  exact agree_chain hp (agree_congr (.eqRefl _) (natCode_congr e.andE₂.eqSymm) y₀)
    (agree_remainder _ _ _ hp)

theorem equation_of_agreement {p d y z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] wellFormed y) (e : Γ ⊢[PRAAx] agreesAt p d y (natCode z)) :
    Γ ⊢[PRAAx] residueEquation p d y z := by
  have ok := integral_of_scalar_agreement hp hy (nat_integral _ _ hp) e
  refine .andI ok ?_
  have test := agree_chain hp (reverse_agreement hp e) (scalar_residue p d y hp ok)
  have r := residues hp (q_agree_embed hp test)
  exact r.eqTrans (Division.div_mod_of_lt (Common.pos_pw (Common.pos_of_two_le hp.andE₁) d)
    (scalar_residue_lt p d y hp)).andE₂

/-- Cancelling a clearing factor `p^a` reduces a congruence modulo `p^(a + b)`
to a congruence modulo `p^b` when the right-hand side is divisible by `p^a`. -/
theorem drop_scale_power (p a b x y z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] agreesAt p (a + b) (multiply (natCode (pw p a)) x) (natCode y))
    (r : Γ ⊢[PRAAx] rem y (pw p (a + b)) ≐ rem (pw p a * z) (pw p (a + b))) :
    Γ ⊢[PRAAx] agreesAt p b x (natCode z) := by
  have comp := agree_chain hp e (agree_congr (.eqRefl _) (natCode_multiply _ _).eqSymm
    (natural_agreement hp r))
  refine cancel_divisible_power p b a _ hp (add_guard _ _) ?_
  exact sDivisible_congr_all (.eqRefl p) (add_comm a b)
    ((multiply_add _ _ _).eqTrans (add_congr (.eqRefl _) (multiply_negative _ _))).eqSymm comp

/-- Passing from precision `2d` to `d` cancels the extra factor `p^d`. -/
theorem drop_scale (p d x y z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] agreesAt p (d + d) (multiply (natCode (pw p d)) x) (natCode y))
    (r : Γ ⊢[PRAAx] rem y (pw p (d + d)) ≐ rem (pw p d * z) (pw p (d + d))) :
    Γ ⊢[PRAAx] agreesAt p d x (natCode z) :=
  drop_scale_power p d d x y z hp e r

/-- Derive both `p`-integrality of `x` and modulo-`p^b` residue equality with `z`
from a scaled congruence modulo `p^(a + b)` with `p^a * z`. -/
theorem residue_equation_of_scaled_congruence (p a b x y z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] wellFormed x)
    (e : Γ ⊢[PRAAx] agreesAt p (a + b) (multiply (natCode (pw p a)) x) (natCode y))
    (r : Γ ⊢[PRAAx] rem y (pw p (a + b)) ≐ rem (pw p a * z) (pw p (a + b))) :
    Γ ⊢[PRAAx] residueEquation p b x z :=
  equation_of_agreement hp hx (drop_scale_power p a b x y z hp e r)

/-- From `p^(2d) * g ≡ y (mod p^(2d))` and `y ≡ p^d * z (mod p^(2d))`, deduce
both that `p^d * g` is integral at `p` and `p^d * g ≡ z (mod p^d)`. -/
theorem half_precision_cleared_descent (p d g y z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] agreesAt p (d + d) (multiply (natCode (pw p (d + d))) g) (natCode y))
    (r : Γ ⊢[PRAAx] rem y (pw p (d + d)) ≐ rem (pw p d * z) (pw p (d + d))) :
    Γ ⊢[PRAAx] residueEquation p d (multiply (natCode (pw p d)) g) z := by
  have eqMul : Γ ⊢[PRAAx] multiply (natCode (pw p d)) (multiply (natCode (pw p d)) g) ≐
      multiply (natCode (pw p (d + d))) g :=
    (multiply_associative _ _ _).eqSymm.eqTrans
      (multiply_congr ((natCode_multiply _ _).eqTrans (natCode_congr (pw_add p d d).eqSymm)) (.eqRefl _))
  exact residue_equation_of_scaled_congruence p d d (multiply (natCode (pw p d)) g) y z hp
    (multiply_guard _ _) (agree_congr eqMul.eqSymm (.eqRefl _) e) r

#print axioms agreement_of_equation
#print axioms equation_of_agreement
#print axioms drop_scale_power
#print axioms drop_scale
#print axioms residue_equation_of_scaled_congruence
#print axioms half_precision_cleared_descent

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
