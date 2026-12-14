import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ScaledDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateDivision

/-! # Quotient of a coefficient determined up to multiplication by p

An equality after one factor of p still determines divisibility by
p^j and, with one more digit, the projection of the exact quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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
open HeckeColengthResidueSums (scalar_vector_at)
open ModularArithmetic (power_dvd_of_scaled_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parameter_divisible (p k j D A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] le (succ j) k)
    (eq : Γ ⊢[PRAAx] scalarVector (pw p k) D p A ≐ scalarVector (pw p k) D (pw p (succ j)) B) :
    Γ ⊢[PRAAx] vectorMultiple D (pw p j) A := by
  unfold vectorMultiple
  ipra_enter [hl] with [hp,hj,eq] using [subst_scalarVector,subst_entry,pw]
  ipra_scope l sh Δ shifting [p,k,j,D,A,B]
  apply power_dvd_of_scaled_residue p' k' j' _ (entry B' l) hp hj
  exact (scalar_vector_at _ _ _ _ _ hl).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl _)).eqTrans (scalar_vector_at _ _ _ _ _ hl))

theorem parameter_quotient (p k j D I A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt (succ j) k) (hi : Γ ⊢[PRAAx] le I D)
    (norm : Γ ⊢[PRAAx] scalarVector (pw p k) D one A ≐ A)
    (eq : Γ ⊢[PRAAx] scalarVector (pw p k) D p A ≐ scalarVector (pw p k) D (pw p (succ j)) B) :
    Γ ⊢[PRAAx] vectorMultiple D (pw p j) A ⋏
      scalarVector p I one (quotientVector (pw p j) D A) ≐ scalarVector p I one B := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have div := parameter_divisible _ _ _ _ _ _ pos (le_of_lt hj) eq
  have exactQ := exact_quotient _ _ _ _ (pw_one_le pos j) norm div
  have factor := (pw_succ (Γ := Γ) p j).eqTrans (mul_comm _ _)
  refine .andI div (packet_scalar_cancel p k D I (pw p (succ j)) _ _ hp (pw_one_le pos _)
    (WeightedMangoldt.pw_lt_exp hp.andE₁ hj) hi ?_)
  refine Prf.eqTrans ?_ eq
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ exactQ)
  refine Prf.eqTrans ?_ (scalar_vector_multiply _ _ _ _ _ (pw_one_le pos k)).eqSymm
  ipra_rw [factor] using [subst_scalarVector]

#print axioms parameter_divisible
#print axioms parameter_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
