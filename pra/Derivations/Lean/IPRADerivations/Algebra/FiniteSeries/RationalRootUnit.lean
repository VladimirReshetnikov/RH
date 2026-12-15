import IPRADerivations.Algebra.FiniteSeries.RationalRootPrefix
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPowers

/-! # The unit in the comparison of rational and modular series

The constant coefficient has clearing factor one. All later coefficients
of the singleton polynomial are read by zero extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton singleton_lookup)
open LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding
  (padded subst_padded padded_inside padded_outside)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (nat_integral scalar_residue reverse_agreement
  residues q_agree_embed subst_scalarResidue)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (subst_integral)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_entry_unit (p k F R S X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X zero scalarOne (coeffUnit (pw p k) F R S) := by
  have eq : Γ ⊢[PRAAx] multiply (natCode (pw p zero)) scalarOne ≐ natCode one :=
    (natCode_multiply _ one).eqTrans (natCode_congr ((Common.mul_one_right _).eqTrans (pw_zero p)))
  have pos := le_trans Common.one_le_two hq
  have h := nat_integral p one hp
  have r := residues hp (q_agree_embed hp (reverse_agreement hp (scalar_residue p k _ hp h)))
  simp only [scaledEntry,scaledRationalAt]
  ipra_rw [eq] using [subst_scalarResidue,subst_integral,subst_coeffScale]
  refine .andI h (Prf.eqTrans ?_ (coeff_scale_residue _ _ _ _ _ pos r).eqSymm)
  have sq := unit_square (pw p k) F R S hq hF hR
  refine sq.eqSymm.eqTrans ((one_product _ _ _ _ _ _ pos).eqSymm.eqTrans ?_)
  exact scalar_right_congr _ _ _ (sq.eqTrans (coeff_power_zero _ _ _ _ _).eqSymm)

theorem scaled_singleton_at (p k F R S X N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i (padded (singleton scalarOne) one i)
      (entry (jetUnit (pw p k) F R S N) i) := by
  refine scaled_entry_congr (.eqRefl _) (sequence_decode constantBody hi) ?_
  ipra_cases (zero_or_succ i) as [z,s] with [hp,hq,hF,hR]
  · ipra_rw [z] using [subst_scaledEntry,subst_padded,subst_inst2]
    refine scaled_entry_congr ((padded_inside _ _ _ (le_refl one)).eqTrans
      (singleton_lookup _)) (constant_zero _ _ _) ?_
    exact scaled_entry_unit _ _ _ _ _ _ hp hq hF hR
  · ipra_rw [s] using [subst_scaledEntry,subst_padded,subst_inst2]
    refine scaled_entry_congr (padded_outside _ _ _ (Common.one_le_succ _)) (constant_succ _ _ _ _) ?_
    have e := scaled_rational_zero p k F R S X (succ (pred i)) hp
    exact .andI e.andE₁ e.andE₂.eqSymm

#print axioms scaled_entry_unit
#print axioms scaled_singleton_at

end LeanProofs.IPRA.Algebra.FiniteSeries
