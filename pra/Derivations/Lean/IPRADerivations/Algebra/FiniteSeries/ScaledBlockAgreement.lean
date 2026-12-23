import IPRADerivations.Algebra.FiniteSeries.WordBlockReadback
import IPRADerivations.Algebra.FiniteSeries.RationalRootFold

/-! # From an integral scaled coefficient to a cleared block comparison

A regular coefficient read clears by p^d. Transfer complete blocks
of the parameter power into the scalar, then clear the denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalSupMetric (denominatorOf)
open RationalPrimeDivisibility (residue scalarResidue denominator_inverse)
open RationalDeterminantPrimeIntegral (integral)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {p k F R S X U D d y Y : PTm n}

theorem clear_integral_scale (F A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hy : Γ ⊢[PRAAx] integral p y) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (denominatorOf y) (coeffScale q F (scalarResidue p k y) A) ≐
      coeffScale q F (residue q y) A := by
  intro q
  let a := residue q y
  let b := denominatorOf y
  let u := PowerResidue.inv b q
  have pos := le_trans Common.one_le_two hq
  refine (scale_mul _ _ _ _ _ pos).eqTrans (coeff_scale_residue _ _ _ _ _ pos ?_)
  refine (Euler.rem_mul_rem hq b (a*u)).eqTrans ?_
  have move : Γ ⊢[PRAAx] b * (a*u) ≐ a * (b*u) := by ipra_ring
  refine (rem_of_eq move).eqTrans ?_
  exact (Division.rem_mul_congr_all (.eqRefl _) (denominator_inverse p k y hp hy)).eqTrans
    (rem_of_eq (Common.mul_one_right a))

theorem block_agreement_of_scaled_entry
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p (d+d)) F R S X D ≐ coeffScale (pw p (d+d)) F p U)
    (read : Γ ⊢[PRAAx] scaledEntry p (d+d) F R S X d y Y) :
    Γ ⊢[PRAAx] blockAgreement p d F R S D X U y Y := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have split := (div_mod_at (x := d) (Common.pos_of_one_le hD)).andE₁
  have raised := scaled_rational_split _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR split root read.andE₁
  exact ((scalar_right_congr _ _ _ (read.andE₂.eqTrans raised.andE₂)).eqTrans
    (clear_integral_scale _ _ hp hq raised.andE₁)).eqSymm

#print axioms clear_integral_scale
#print axioms block_agreement_of_scaled_entry

end LeanProofs.IPRA.Algebra.FiniteSeries
