import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelForward

/-! # An isogeny factor from the leading unit

For π = X^I L with L J = 1, take K = X^(D−I) V J. This gives
K π = p even at I = D, without a separate norm computation. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isogenyComplement (q D I R S V J : PTm n) :=
  kernelScale q D R S I (MonicBasis.basis q D one) V J

theorem isogeny_factor_of_unit (q p D I R S U V P L J : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (fac : Γ ⊢[PRAAx] P ≐ monicMul q D R S (generatorPower q D R S I) L)
    (ij : Γ ⊢[PRAAx] monicMul q D R S L J ≐ unit (monicPacket q D R S)) :
    Γ ⊢[PRAAx] isogenyFactor q p D I R S P (isogenyComplement q D I R S V J) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have pos := le_trans Common.one_le_two hq
  have hD := le_trans Common.one_le_two dim
  have comp := kernel_scale q D R S p I (MonicBasis.basis q D one) U V J hq hD hR hi root inv
  refine .andI ((scalar_right_congr _ _ _ fac).eqTrans
    (project_multiple p q D I R S U L hp hq div lo hi dim hR low root)) ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) fac).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hD hR).eqSymm.eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hD).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl L)
    ((coeff_mul_comm _ _ _ _ _ _ pos hD).eqTrans comp.eqSymm)).eqTrans ?_
  exact (monic_scalar_right _ _ _ _ _ _ _ pos hD).eqTrans (scalar_right_congr _ _ _ ij)

#print axioms isogeny_factor_of_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
