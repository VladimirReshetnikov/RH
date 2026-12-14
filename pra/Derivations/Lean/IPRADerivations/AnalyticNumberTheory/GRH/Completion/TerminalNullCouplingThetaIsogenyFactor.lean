import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeResult

/-! # Removing the common isogeny factor at finite precision

Use a complementary factor K with KP = p. This works in both
branches, including when the parameter P is a zero divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

def isogenyFactor (q p D I R S P K : PTm n) :=
  scalarVector p I one P ≐ digitRows p I zero ⋏
    monicMul q D R S K P ≐ scalarVector q D p (unit (monicPacket q D R S))
ipra_subst isogenyFactor [subst_scalarVector,subst_digitRows,subst_monicMul,subst_unit,subst_monicPacket]

theorem isogeny_factor_action (q p D I R S U V P K A : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor q p D I R S P K) :
    Γ ⊢[PRAAx] monicMul q D R S K (monicMul q D R S P A) ≐ scalarVector q D p A := by
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  refine (coeff_mul_assoc q D R S K P A hq hD hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ factor.andE₂ (.eqRefl A)).eqTrans ((monic_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [monic_unit_action _ _ _ _ _ hq hD hR,scalar_vector_multiply _ _ _ _ _ pos,
    Common.mul_one_right] using [subst_scalarVector]

theorem isogeny_extract (q p D I R S U V P K A B j : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor q p D I R S P K)
    (eq : Γ ⊢[PRAAx] monicMul q D R S P A ≐
      scalarVector q D (pw p j) (monicMul q D R S P B)) :
    Γ ⊢[PRAAx] scalarVector q D p A ≐ scalarVector q D (pw p (succ j)) B := by
  have pos := le_trans Common.one_le_two packet.andE₂.andE₁
  have hD := le_trans Common.one_le_two packet.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have act := fun X => isogeny_factor_action q p D I R S U V P K X packet factor
  refine (act A).eqSymm.eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl K) eq).eqTrans ?_)
  refine (monic_scalar_right _ _ _ _ _ _ _ pos hD).eqTrans ?_
  refine (scalar_right_congr _ _ _ (act B)).eqTrans ((scalar_vector_multiply _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [pw_succ] using [subst_scalarVector]

theorem project_isogeny_power (q p D I R S U V P K j : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor q p D I R S P K)
    (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] scalarVector p I one (monicPower q D R S P j) ≐ digitRows p I zero := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,_,hR,low,_,_⟩
  ipra_rw [Common.pos_of_one_le hj,monic_power_succ] using [subst_scalarVector,subst_monicPower]
  refine (project_monic_mul p q D I R S zero _ _ hp hq div lo hi hR low).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) factor.andE₁).eqTrans (empty_product _ _ _ _ _)

#print axioms isogeny_factor_action
#print axioms isogeny_extract
#print axioms project_isogeny_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
