import IPRADerivations.Algebra.FiniteSeries.RationalRootFold
import IPRADerivations.Algebra.FiniteSeries.RationalRootSeries

/-! # Clear a scaled rational coefficient at double precision

Use a root of X^D = pU in any coefficient algebra with UV = 1.
The root degree D and the width F are independent. The block version
allows additional powers of p in the input denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.BlockComplement (block_complement)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (scalarResidue scalar_drop)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def clearedScalar (p d F R S y : PTm n) :=
  let q := pw p (d+d)
  coeffScale q F (scalarResidue p (d+d) (multiply (natCode q) y)) (coeffUnit q F R S)

theorem block_coefficient_target (p F R S D X U V d t r y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F)) (hD : Γ ⊢[PRAAx] le one D)
    (split : Γ ⊢[PRAAx] d ≐ D*t+r)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+t))) y)) :
    let q := pw p (d+d)
    (Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) →
    (Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] integral p (multiply (natCode q) y) ⋏
      coeffMul q F R S (degreeFactor q F R S X V D d)
        (blockCoefficient p (d+d) F R S X U d t r y) ≐ clearedScalar p d F R S y) := by
  intro q root inv
  have pos := le_trans Common.one_le_two hq
  have parts := degree_factor_split q F R S p D d X U V t r hq hF hR hD split root inv
  have c := scalar_drop p d t y hp (block_complement D d t r hD split).andE₁ hi
  refine .andI c.andE₁ ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (scalar_right_congr _ _ _ parts).eqTrans ?_
  exact (scale_mul _ _ _ _ _ pos).eqTrans (coeff_scale_residue _ _ _ _ _ pos c.andE₂)

theorem scaled_entry_target (p F R S D X U V d y a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F)) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] scaledEntry p (d+d) F R S X d y a) :
    let q := pw p (d+d)
    (Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) →
    (Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] integral p (multiply (natCode q) y) ⋏
      coeffMul q F R S (degreeFactor q F R S X V D d) a ≐ clearedScalar p d F R S y) := by
  intro q root inv
  have split := (div_mod_at (x := d) (Common.pos_of_one_le hD)).andE₁
  have scale := scaled_rational_split p (d+d) F R S D X U d _ _ y hp hq hF hR split root h.andE₁
  have full := block_coefficient_target p F R S D X U V d _ _ y hp hq hF hR hD split scale.andE₁ root inv
  exact .andI full.andE₁ ((mul_pair_congr _ _ _ _ (.eqRefl _) (h.andE₂.eqTrans scale.andE₂)).eqTrans full.andE₂)

#print axioms block_coefficient_target
#print axioms scaled_entry_target

end LeanProofs.IPRA.Algebra.FiniteSeries
