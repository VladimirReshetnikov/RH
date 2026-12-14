import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinWeight

/-! At summation order zero the cleared exponential has unit scalar weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalIntegerNormalization (subst_normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exp_ratio_unit (p : PTm n) :
    Γ ⊢[PRAAx] expRatio p zero zero ≐ natCode one := by
  unfold expRatio TerminalJetExponential.divisor
  have h : Γ ⊢[PRAAx] Products.fact zero ≐ one := fact_zero zero
  ipra_rw [pw_zero p,h,one_mul one] using [subst_normalize,ZT.subst_ofNat]

theorem weight_unit (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) :
    Γ ⊢[PRAAx] weight p k zero zero ≐ one := by
  unfold weight
  ipra_rw [exp_ratio_unit p] using [subst_scalarResidue]
  have r := SourceEvaluation.residues hp (q_agree_embed hp
    (scalar_residue p k _ hp (VectorJet.nat_integral p one hp)))
  have pos := Common.pos_of_two_le hq
  exact (Division.div_mod_of_lt pos (scalar_residue_lt p k _ hp)).andE₂.eqSymm.eqTrans
    (r.eqSymm.eqTrans (Division.div_mod_of_lt pos (x := one) hq).andE₂)

#print axioms exp_ratio_unit
#print axioms weight_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
