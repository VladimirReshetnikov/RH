import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelFactor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # Cancel a scaled parameter in the residue projection

A complementary parameter power turns the equality into one scaled by
p^(j+1). One more digit determines each coordinate modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open PrimePowerCancellation (cancel_small_scalar)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_scalar_cancel (p k D I c A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] lt c (pw p k))
    (hi : Γ ⊢[PRAAx] le I D)
    (eq : Γ ⊢[PRAAx] scalarVector (pw p k) D c A ≐ scalarVector (pw p k) D c B) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hc,small,hi,eq] using [subst_prime,subst_scalarVector,subst_entry,pw]
  ipra_scope l sh Δ shifting [p,k,D,c,A,B]
  have high := lt_of_lt_of_le hl hi
  refine (project_at _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hl).eqSymm)
  refine cancel_small_scalar p' k' c' _ _ hp hc small ?_
  exact (scalar_vector_at (pw p' k') D' c' A' l high).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl _)).eqTrans (scalar_vector_at (pw p' k') D' c' B' l high))

theorem parameter_cancel_scaled (p k D I R S U V A B j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt (succ j) k)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (eq : let q := pw p k
      Γ ⊢[PRAAx] scalarVector q D (pw p j) (monicMul q D R S (generatorPower q D R S I) A) ≐
        scalarVector q D (pw p j) (monicMul q D R S (generatorPower q D R S I) B)) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B := by
  have pos := le_trans Common.one_le_two packet.andE₁
  have small := lt_congr (pw_succ p j) (.eqRefl _) (WeightedMangoldt.pw_lt_exp packet.andE₁ hj)
  exact packet_scalar_cancel p k D I (pw p j * p) A B hp (Common.one_le_mul _ _ (pw_one_le pos j) pos)
    small packet.andE₂.andE₂.andE₂.andE₂.andE₁ (replace_generator_factor (pw p k) p D I R S U V (pw p j) A B packet eq)


#print axioms packet_scalar_cancel
#print axioms parameter_cancel_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
