import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinWeight

/-! Change the clearing exponent at fixed residue precision.

The rational identity comes first. At a degree j large enough for
the m-th denominator, both ratios are integral at p and we may
transfer the identity to residues by multiplying by a natural. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalIntegerNormalization (subst_normalize)
open TerminalJetExponential (divisor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exp_ratio_shift (p d j m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] multiply (expRatio p j m) (natCode (pw p (monus d j))) ≐ expRatio p d m := by
  refine (multiply_commutative _ _).eqTrans ?_
  refine (scale_fraction _ _ _ (divisor_positive p m hp)).eqSymm.eqTrans ?_
  have factor := (congrAp2 powF (eq_add_of_le hj) (.eqRefl p)).eqTrans (pw_add p j (monus d j))
  have eq : Γ ⊢[PRAAx] pw p (monus d j) * (pw p j * one) ≐ pw p d * one := by
    ipra_rw [factor]
    ipra_ring
  unfold expRatio
  ipra_rw [eq] using [subst_normalize,ZT.subst_ofNat]

theorem weight_shift (p k d j m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j d) (hm : Γ ⊢[PRAAx] le (m+m) j) :
    Γ ⊢[PRAAx] rem (weight p k d m) (pw p k) ≐
      rem (pw p (monus d j) * weight p k j m) (pw p k) := by
  have big := scalar_residue p k _ hp (exp_ratio_integral p d m hp (le_trans hm hj))
  have small := scalar_residue p k _ hp (exp_ratio_integral p j m hp hm)
  have scaled := VectorJet.multiply_natural (pw p (monus d j)) hp small
  have right := agree_congr (exp_ratio_shift p d j m hp hj) (natCode_congr (mul_comm _ _)) scaled
  exact SourceEvaluation.residues hp
    (q_agree_embed hp (agree_chain hp (VectorJet.reverse_agreement hp big) right))

#print axioms exp_ratio_shift
#print axioms weight_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
