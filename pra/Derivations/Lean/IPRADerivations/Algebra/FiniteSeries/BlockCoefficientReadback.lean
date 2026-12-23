import IPRADerivations.Algebra.FiniteSeries.ParameterPartPower
import IPRADerivations.Algebra.FiniteSeries.RationalRootSeries
import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PowerReadback
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling

/-! # Reading the scalar of a rational parameter block

The input compares the signed numerator and denominator by multiplication
at one precision. No denominator is inverted until integrality follows.
The degree of the parameter is independent of the width of the algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open ModularArithmetic (scalar_comparison_at)
open Primes (prime)
open RationalSupMetric (denominatorOf)
open RationalNormalForm (wellFormed)
open RationalPrimeDivisibility (residue integral_of_power_congruence denominator_inverse scalarResidue)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p k F R S D X U V t r y Y : PTm n}

theorem integral_of_parameter_comparison [MonicCoefficients] [CoordinateCoefficients]
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] lt r k) (hr : Γ ⊢[PRAAx] lt r D)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hy : Γ ⊢[PRAAx] wellFormed y)
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U)
    (inv : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U V ≐ coeffUnit (pw p k) F R S)
    (eq : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (residue q y) (parameterPart q F R S X U t r) ≐
        coeffScale q F (denominatorOf y) Y) :
    Γ ⊢[PRAAx] integral p y := by
  let q := pw p k
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans (Common.one_le_succ r) hk))
  have high := parameter_part_comparison q F R S p D X U V t r (residue q y) (denominatorOf y)
    Y hq hF hR root inv eq
  dsimp only at high
  rw [CoordinateCoefficients.coordinate_scale,CoordinateCoefficients.coordinate_scale] at high
  have read := scalar_comparison_at (i := zero) hF high
  have unit : Γ ⊢[PRAAx] entry (coeffUnit q F R S) zero ≐ one :=
    (entry_congr (MonicCoefficients.unit_basis q F R S hq hF hR) (.eqRefl _)).eqTrans
      ((basis_at q F zero zero hq hF).eqTrans (eqb_of_eq (.eqRefl _)))
  have swap := (mul_comm (Γ := Γ) (pw p r) (pw (residue q y) D)).eqTrans
    ((Common.mul_one_right _).eqSymm.eqTrans (congrMul (.eqRefl _) unit.eqSymm))
  exact integral_of_power_congruence _ hp hk hr hy ((rem_of_eq swap).eqTrans read)

variable [ModularCoefficients]

theorem scalar_of_cleared_comparison (F A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] integral p y)
    (eq : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (residue q y) A ≐ coeffScale q F (denominatorOf y) Y) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F one Y ≐ coeffScale (pw p k) F (scalarResidue p k y) A := by
  let q := pw p k
  let u := PowerResidue.inv (denominatorOf y) q
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have inv := (rem_of_eq (mul_comm u (denominatorOf y))).eqTrans (denominator_inverse p k y hp hy)
  refine (coeff_scale_residue q F _ one Y pos inv).eqSymm.eqTrans ?_
  refine (scale_mul q F _ _ _ pos).eqSymm.eqTrans ((scalar_right_congr _ _ u eq.eqSymm).eqTrans ?_)
  refine (scale_mul q F _ _ _ pos).eqTrans ((coeff_scale_rem _ _ _ _ pos).eqTrans ?_)
  unfold scalarResidue
  ipra_rw [mul_comm u (residue q y)] using [subst_coeffScale,rem,subst_ap2]

variable [MonicCoefficients] [CoordinateCoefficients]

/-- The scalar only needs the additional clearing exponent t for the complete blocks. -/
theorem block_coefficient_of_comparison (d y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] lt r k) (hr : Γ ⊢[PRAAx] lt r D)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U)
    (inv : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U V ≐ coeffUnit (pw p k) F R S)
    (eq : let q := pw p k
      let z := multiply (natCode (pw p (d+t))) y
      Γ ⊢[PRAAx] coeffScale q F (residue q z) (parameterPart q F R S X U t r) ≐
        coeffScale q F (denominatorOf z) Y) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+t))) y) ⋏
      coeffScale (pw p k) F one Y ≐ blockCoefficient p k F R S X U d t r y := by
  have hi := integral_of_parameter_comparison hp hk hr hF hR (multiply_guard _ _) root inv eq
  exact .andI hi (scalar_of_cleared_comparison _ _ hp hi eq)

#print axioms integral_of_parameter_comparison
#print axioms scalar_of_cleared_comparison
#print axioms block_coefficient_of_comparison

end LeanProofs.IPRA.Algebra.FiniteSeries
