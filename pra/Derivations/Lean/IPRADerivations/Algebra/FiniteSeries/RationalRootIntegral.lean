import IPRADerivations.Algebra.FiniteSeries.RationalRootFold

/-! # Scaling an integral rational coefficient by a power of the prime

For an input integral at p, first evaluate its residue times the root
power. Scalar dilation by p to the same degree gives the cleared entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
  (scalarResidue subst_scalarResidue nat_integral multiply_natural scalar_residue
   agree_congr agree_chain reverse_agreement residues q_agree_embed)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_commutative)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral integral_multiply)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def integralRootAt (p k F R S X i x : PTm n) :=
  coeffScale (pw p k) F (scalarResidue p k x) (coeffPower (pw p k) F R S X i)
omit [Coefficients] in
ipra_subst integralRootAt [subst_coeffScale,subst_coeffPower,subst_scalarResidue,pw]

theorem scaled_entry_integral [ModularCoefficients] (p k F R S X i x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i x
      (coeffScale (pw p k) F (pw p i) (integralRootAt p k F R S X i x)) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have hi := integral_multiply _ _ _ hp (nat_integral p (pw p i) hp) hx
  have a := agree_congr (multiply_commutative _ _) (.eqRefl _)
    (multiply_natural (pw p i) hp (scalar_residue p k x hp hx))
  have b := residues hp (q_agree_embed hp (agree_chain hp (reverse_agreement hp a)
    (scalar_residue p k _ hp hi)))
  refine .andI hi ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [mul_comm (pw p i) (scalarResidue p k x)] using [subst_coeffScale]
  exact coeff_scale_residue _ _ _ _ _ pos b

#print axioms scaled_entry_integral

end LeanProofs.IPRA.Algebra.FiniteSeries
