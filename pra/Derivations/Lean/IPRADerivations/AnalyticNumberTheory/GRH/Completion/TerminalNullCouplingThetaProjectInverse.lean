import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketNilpotence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.Algebra.FiniteSeries.GeometricInverse
import IPRADerivations.Algebra.FiniteSeries.HalvingEquation

/-! # Reduction of the two inverses

An inverse of 1 − N reduces to the unit if N reduces to zero.
Halving a coefficient at odd precision reduces to halving its
projection. Both statements allow arbitrary coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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
open ModularArithmetic (halfUnit subst_halfUnit odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_normalize (q p D I R S U V A : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector q D one A) ≐ scalarVector p I one A := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  refine (project_scale _ _ _ _ _ _ pos big div hi).eqTrans ?_
  ipra_rw [scalar_vector_multiply _ _ _ _ _ pos,one_mul] using [subst_scalarVector]

theorem project_inverse_action (q p D I R S U V N G A : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (z : Γ ⊢[PRAAx] scalarVector p I one N ≐ digitRows p I zero)
    (gi : Γ ⊢[PRAAx] sumVector q D (unit (monicPacket q D R S)) (monicMul q D R S N G) ≐ G) :
    Γ ⊢[PRAAx] scalarVector p I one (monicMul q D R S G A) ≐ scalarVector p I one A := by
  have norm := project_normalize _ _ _ _ _ _ _ _ A packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  have step := (project_monic_mul p q D I R S zero N G hp hq div lo hi hR low).eqTrans
    ((mul_pair_congr _ _ _ _ z (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))
  have right := (project_monic_mul p q D I R S zero (monicMul q D R S N G) A hp hq div lo hi hR low).eqTrans
    ((mul_pair_congr _ _ _ _ step (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))
  have left := (scalar_right_congr p I one
    (monic_unit_action q D R S A hq (le_trans lo hi) hR)).eqTrans norm
  refine (scalar_right_congr _ _ _ ((mul_pair_congr q D R S gi.eqSymm (.eqRefl A)).eqTrans
    (add_mul_vec _ _ _ _ _ _ _ big))).eqTrans ?_
  refine (project_sum _ _ _ _ _ _ pos big div hi).eqTrans ?_
  exact (sum_congr _ _ left right).eqTrans ((add_comm_vec _ _ _ _).eqTrans (zero_scalar _ _ _ _ pos))

theorem project_half (q p D I R S U V A : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (oddq : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector q D (halfUnit q) A) ≐
      scalarVector p I (halfUnit p) (scalarVector p I one A) := by
  have norm := project_normalize _ _ _ _ _ _ _ _ A packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  let H := scalarVector q D (halfUnit q) A
  let Z := scalarVector p I one H
  have e := (project_sum p q D I H H pos big div hi).eqSymm.eqTrans
    ((scalar_right_congr p I one (coeff_double_half q D A big oddq)).eqTrans norm)
  have red : Γ ⊢[PRAAx] scalarVector p I one Z ≐ Z := by
    unfold Z
    ipra_rw [scalar_vector_multiply _ _ _ _ _ pos,one_mul] using [subst_scalarVector]
  exact red.eqSymm.eqTrans ((coeff_half_double p I Z pos odd).eqSymm.eqTrans
    (scalar_right_congr _ _ _ e))

#print axioms project_normalize
#print axioms project_inverse_action
#print axioms project_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
