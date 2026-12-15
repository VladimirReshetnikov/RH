import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion

/-! # Products of integral representatives at fixed precision

An exponent attached to each rational input may already clear its
denominator at p. The product then uses the sum of the two exponents.
The modulus stays fixed throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_agreement {p k x y a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x)
    (ha : Γ ⊢[PRAAx] agreesAt p k x (natCode a))
    (hb : Γ ⊢[PRAAx] agreesAt p k y (natCode b)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply x y) (natCode (a*b)) :=
  agree_chain hp (agree_integral_factor hp hx hb) (multiply_natural _ hp ha)

theorem scalar_residue_product (p k x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] rem (scalarResidue p k x * scalarResidue p k y) (pw p k) ≐
      rem (scalarResidue p k (multiply x y)) (pw p k) := by
  have a := product_agreement hp hx (scalar_residue p k x hp hx) (scalar_residue p k y hp hy)
  exact residues hp (q_agree_embed hp (agree_chain hp (reverse_agreement hp a)
    (scalar_residue p k _ hp (integral_multiply _ _ _ hp hx hy))))

theorem cleared_product (p i j x y : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply (natCode (pw p i)) x) (multiply (natCode (pw p j)) y) ≐
      multiply (natCode (pw p (i+j))) (multiply x y) :=
  (RationalNaturalProducts.multiply_shuffle _ _ _ _).eqTrans
    (multiply_congr ((natCode_multiply _ _).eqTrans (natCode_congr (pw_add _ _ _).eqSymm)) (.eqRefl _))

theorem cleared_residue_product (p k i j x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) x))
    (hy : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p j)) y)) :
    let z := multiply (natCode (pw p (i+j))) (multiply x y)
    Γ ⊢[PRAAx] integral p z ⋏
      rem (scalarResidue p k (multiply (natCode (pw p i)) x) *
        scalarResidue p k (multiply (natCode (pw p j)) y)) (pw p k) ≐ rem (scalarResidue p k z) (pw p k) := by
  have pair := Prf.andI (integral_multiply _ _ _ hp hx hy) (scalar_residue_product p k _ _ hp hx hy)
  ipra_rw [cleared_product] at pair using [subst_integral,subst_scalarResidue,rem]
  exact pair

#print axioms product_agreement
#print axioms scalar_residue_product
#print axioms cleared_product
#print axioms cleared_residue_product

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
