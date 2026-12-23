import IPRADerivations.Algebra.FiniteSeries.BlockCoefficientReadback
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Algebra.FiniteSeries.WordIndex

/-! # One cleared comparison for an ordinary rational coefficient

Read a degree-d word of a product at precision p^(2d). The remainder
of d modulo D is below that precision whenever d is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalPrimeDivisibility (residue subst_residue)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def blockAgreement (p d F R S D X U y Y : PTm n) :=
  let q := pw p (d+d)
  let t := quo d D
  let z := multiply (natCode (pw p (d+t))) y
  coeffScale q F (residue q z) (parameterPart q F R S X U t (rem d D)) ≐
    coeffScale q F (denominatorOf z) Y

omit [Coefficients] in
ipra_subst blockAgreement [subst_coeffScale,subst_residue,subst_parameterPart,subst_denominatorOf,
  subst_multiply,subst_natCode,pw,quo,rem,subst_ap2]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem word_product_of_block_agreement (p d F R S D X U V L A B i y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] word d L i d)
    (root : Γ ⊢[PRAAx] coeffPower (pw p (d+d)) F R S X D ≐ coeffScale (pw p (d+d)) F p U)
    (inv : Γ ⊢[PRAAx] coeffMul (pw p (d+d)) F R S U V ≐ coeffUnit (pw p (d+d)) F R S) :
    let q := pw p (d+d)
    let Y := entry (jetMul q F R S (wordLength d L) A B) (wordIndex d L i d)
    (Γ ⊢[PRAAx] blockAgreement p d F R S D X U y Y) →
    (Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+quo d D))) y) ⋏
      Y ≐ blockCoefficient p (d+d) F R S X U d (quo d D) (rem d D) y) := by
  intro q Y eq
  have split := div_mod_at (x := d) (Common.pos_of_one_le hD)
  have low := le_congr (.eqRefl _) split.andE₁.eqSymm (le_add_left _ _)
  have hk : Γ ⊢[PRAAx] lt (rem d D) (d+d) := lt_of_le_of_lt low
    (le_congr (succ_eq_add_one d).eqSymm (.eqRefl _) (Common.add_le_add (le_refl d) hd))
  have read := block_coefficient_of_comparison (t := quo d D) (Y := Y) d y hp hk split.andE₂
    hF hR root inv eq
  have addr := word_index_lt d L i d hi (le_refl d)
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (d+d)
  have fixed : Γ ⊢[PRAAx] coeffScale q F one Y ≐ Y :=
    (jet_scale_at _ _ _ _ _ _ addr).eqSymm.eqTrans
      (entry_congr (jet_scale_one_product q F R S _ A B pos) (.eqRefl _))
  exact .andI read.andE₁ (fixed.eqSymm.eqTrans read.andE₂)

#print axioms word_product_of_block_agreement

end LeanProofs.IPRA.Algebra.FiniteSeries
