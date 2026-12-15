import IPRADerivations.Algebra.DividedPowers.TableScaledDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.Algebra.DividedPowers.TablePrimeRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelForward

/-! # Cancelling one factor p in a constant-table identity

Read the degree-zero coefficient. The error term may be an arbitrary
divided-power table multiplied by p times the parameter. Cancelling p
before projection makes the parameter factor vanish in the residue. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packetTableContext (q p D I R S U V d : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) : TableContext Γ :=
  let bounds := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  ⟨q, D, R, S, d, packet.andE₂.andE₁, le_trans Common.one_le_two bounds.andE₁,
    bounds.andE₂.andE₁⟩

theorem packet_cancel_table (p k D I R S U V d X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le two k) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (eq : let q := pw p k
      let c := packetTableContext q p D I R S U V d packet
      let ρ := generatorPower q D R S I
      ∃ Z : Carrier c, tableScalar c p * constantTable c X =
        tableScalar c p * constantTable c Y + tableScalar c p * constantTable c ρ * Z) :
    Γ ⊢[PRAAx] scalarVector p I one X ≐ scalarVector p I one Y := by
  let q := pw p k
  let c := packetTableContext q p D I R S U V d packet
  let ρ := generatorPower q D R S I
  obtain ⟨E, scaled⟩ := scaled_constant_difference c p ρ X Y hd eq
  let W := coeffAdd c.q c.F Y (coeffMul c.q c.F c.R c.S ρ E)
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₁
  have small := lt_congr (Common.pw_one p) (.eqRefl _) (WeightedMangoldt.pw_lt_exp hp.andE₁ hk)
  refine (packet_scalar_cancel _ _ _ _ _ _ _ hp (le_trans Common.one_le_two hp.andE₁) small dim
    scaled).eqTrans ?_
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp₂,hq,div,hI,_,big,hR,low,root,_⟩
  exact project_difference p q D I R S U W Y E hp₂ hq div hI dim big hR low root (.eqRefl _)

#print axioms packetTableContext
#print axioms packet_cancel_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
