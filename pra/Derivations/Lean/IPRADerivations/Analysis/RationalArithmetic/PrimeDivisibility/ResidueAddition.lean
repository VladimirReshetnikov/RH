import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Addition of rational representatives after clearing

Both inputs use a common clearing exponent. The modulus can be any
power of the same prime, including the zeroth power. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply add)
open RationalAlgebra (multiply_add)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalSyntheticBounds (natCode natCode_add)
open RationalDeterminantPrimeIntegral (integral integral_add subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_residue_add (p k x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] rem (scalarResidue p k x + scalarResidue p k y) (pw p k) ≐
      rem (scalarResidue p k (add x y)) (pw p k) := by
  have a := agree_congr (.eqRefl _) (natCode_add _ _)
    (agree_add hp (scalar_residue p k x hp hx) (scalar_residue p k y hp hy))
  exact residues hp (q_agree_embed hp (agree_chain hp (reverse_agreement hp a)
    (scalar_residue p k _ hp (integral_add _ _ _ hp hx hy))))

theorem cleared_residue_add (p k i x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) x))
    (hy : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) y)) :
    let z := multiply (natCode (pw p i)) (add x y)
    Γ ⊢[PRAAx] integral p z ⋏
      rem (scalarResidue p k (multiply (natCode (pw p i)) x) +
        scalarResidue p k (multiply (natCode (pw p i)) y)) (pw p k) ≐ rem (scalarResidue p k z) (pw p k) := by
  have pair := Prf.andI (integral_add _ _ _ hp hx hy) (scalar_residue_add p k _ _ hp hx hy)
  ipra_rw [← multiply_add] at pair using [subst_integral,subst_scalarResidue,rem]
  exact pair

theorem cleared_residue_zero (p k i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let z := multiply (natCode (pw p i)) scalarZero
    Γ ⊢[PRAAx] integral p z ⋏ rem (scalarResidue p k z) (pw p k) ≐ zero := by
  have h := nat_integral p zero hp
  have r := residues hp (q_agree_embed hp (reverse_agreement hp (scalar_residue p k _ hp h)))
  have pair := Prf.andI h (r.eqTrans (rem_zero _))
  ipra_rw [RationalDivision.multiply_zero_right] using [subst_integral,subst_scalarResidue,rem]
  exact pair

#print axioms scalar_residue_add
#print axioms cleared_residue_add
#print axioms cleared_residue_zero

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
