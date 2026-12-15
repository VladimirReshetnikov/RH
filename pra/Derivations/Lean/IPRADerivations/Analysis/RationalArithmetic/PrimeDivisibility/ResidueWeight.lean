import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion

/-! # Dividing a cleared coefficient by a natural prime to the modulus -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalNaturalFractions (unitWeight unit_weight_cancel)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize subst_integral)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_residue_unweight (p k i x b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le one b) (unit : Γ ⊢[PRAAx] neg (dvd p b))
    (h : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) x)) :
    let T := multiply (natCode (pw p i)) x
    let U := multiply (natCode (pw p i)) (unitWeight x b)
    Γ ⊢[PRAAx] integral p U ⋏
      rem (scalarResidue p k U * b) (pw p k) ≐ rem (scalarResidue p k T) (pw p k) := by
  intro T U
  have eq : Γ ⊢[PRAAx] unitWeight T b ≐ U := multiply_associative _ _ _
  have hu : Γ ⊢[PRAAx] integral p U := by
    ipra_rw [eq.eqSymm] using [subst_integral]
    exact integral_multiply _ _ _ hp h (integral_normalize p b _ hp hb unit)
  have cancel := (unit_weight_cancel T b hb (multiply_guard _ _)).eqTrans (multiply_congr eq (.eqRefl _))
  have a := agree_congr cancel.eqSymm (.eqRefl _) (multiply_natural b hp (scalar_residue p k U hp hu))
  exact .andI hu (residues hp (q_agree_embed hp
    (agree_chain hp (reverse_agreement hp a) (scalar_residue p k T hp h))))

#print axioms cleared_residue_unweight

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
