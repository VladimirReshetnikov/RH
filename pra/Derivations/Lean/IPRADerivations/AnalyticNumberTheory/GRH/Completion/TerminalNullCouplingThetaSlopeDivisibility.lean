import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeProgram
import IPRADerivations.Algebra.FiniteSeries.DilationVanishing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorDivisibility

/-! # Two divisibility checks for a single slope

Scalar division must work throughout the packet. On the first b
coordinates the right side must also admit an extra factor of p.
At the derivative weights these tests suffice simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (vector_necessary vector_sufficient)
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
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slopeDivisible (q p D b j B : PTm n) :=
  let c := inst2 derivativeWeight j p
  vectorDivisible q D c B ⋏ vectorDivisible q b (c*p) B
ipra_subst slopeDivisible [subst_inst2,subst_vectorDivisible]

theorem slope_necessary (p d j D b R S U V A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D b R S U V)
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] scalarVector q D (inst2 derivativeWeight j p)
        (monicMul q D R S (generatorPower q D R S b) A) ≐ B) :
    Γ ⊢[PRAAx] slopeDivisible (pw p (d+d)) p D b j B := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨pos,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have hc := derivative_weight_pos p j hp hj
  refine .andI (vector_necessary _ _ _ _ _ _ (le_trans Common.one_le_two hq) hc (le_refl _) eq) ?_
  exact slope_zero_necessary _ _ _ _ _ _ _ hp hj hi eq
    (project_multiple _ _ _ _ _ _ _ _ pos hq div lo hi dim hR low root)

theorem slope_sufficient (p d j D b R S U V B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j) (hd : Γ ⊢[PRAAx] le j d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D b R S U V)
    (red : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D one B ≐ B)
    (div : Γ ⊢[PRAAx] slopeDivisible (pw p (d+d)) p D b j B) :
    let q := pw p (d+d)
    let c := inst2 derivativeWeight j p
    Γ ⊢[PRAAx] scalarVector q D c (monicMul q D R S (generatorPower q D R S b)
      (slopeQuotient q p D b R S V c B)) ≐ B := by
  have pos := le_trans Common.one_le_two packet.andE₂.andE₁
  have hi := packet.andE₂.andE₂.andE₂.andE₂.andE₁
  have eq := vector_sufficient _ _ _ _ pos (derivative_weight_pos p j hp hj) red div.andE₁
  exact slope_quotient _ _ _ _ _ _ _ _ _ _ packet eq
    (slope_zero_sufficient _ _ _ _ _ _ _ hp hj hd hi eq div.andE₂)

#print axioms slope_necessary
#print axioms slope_sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
