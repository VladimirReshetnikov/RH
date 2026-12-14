import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyFactor

/-! # The nonlinear coefficient in the isogeny recursion

In degree j the smaller coefficients give p^j H. Inverting the
factor 1−N inside the scaled equation fixes the projection of the
quotient without a loss of precision along the recursion. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

theorem isogeny_coefficient (p k D I R S U V P K j N A H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt (succ j) k)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p k) p D I R S P K)
    (z : Γ ⊢[PRAAx] scalarVector p I one N ≐ digitRows p I zero)
    (norm : Γ ⊢[PRAAx] scalarVector (pw p k) D one A ≐ A)
    (eq : let q := pw p k
      let mul := monicMul q D R S
      Γ ⊢[PRAAx] mul P A ≐ sumVector q D (mul P (scalarVector q D (pw p j) H)) (mul N (mul P A))) :
    Γ ⊢[PRAAx] vectorMultiple D (pw p j) A ⋏
      scalarVector p I one (quotientVector (pw p j) D A) ≐ scalarVector p I one H := by
  let q := pw p k
  let G := geometric q D R S N (D*k)
  let B := monicMul q D R S P A
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have dim := packet.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₂.andE₁
  have hR := dim.andE₂.andE₂.andE₁
  have nil := packet_nilpotent p k D I R S U V N packet z
  have inv := geometric_inverse q D R S N _ pos hD nil
  have sol := geometric_equation_scaled q D R S G N B (pw p j) P H hq hD hR inv
    (eq.eqTrans (sum_congr _ _ (monic_scalar_right _ _ _ _ _ _ _ pos hD) (.eqRefl _)))
  have red := (monic_unit_action q D R S B hq hD hR).eqTrans (one_product _ _ _ _ _ _ pos)
  have clear := isogeny_extract q p D I R S U V P K A (monicMul q D R S G H) j packet factor
    (sol.eqTrans red).eqSymm
  have value := parameter_quotient p k j D I A _ hp hj dim.andE₁ norm clear
  exact .andI value.andE₁ (value.andE₂.eqTrans (project_inverse_action _ _ _ _ _ _ _ _ _ _ _ packet z inv))

theorem isogeny_high (p k D I R S U V P K j A H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt (succ (succ j)) k)
    (high : Γ ⊢[PRAAx] le one j)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p k) p D I R S P K)
    (norm : Γ ⊢[PRAAx] scalarVector (pw p k) D one A ≐ A)
    (eq : let q := pw p k
      let mul := monicMul q D R S
      Γ ⊢[PRAAx] mul P A ≐ sumVector q D (mul P (scalarVector q D (pw p (succ j)) H))
        (mul (monicPower q D R S P (succ j)) A)) :
    Γ ⊢[PRAAx] vectorMultiple D (pw p (succ j)) A ⋏
      scalarVector p I one (quotientVector (pw p (succ j)) D A) ≐ scalarVector p I one H := by
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  refine isogeny_coefficient _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hj packet factor
    (project_isogeny_power _ _ _ _ _ _ _ _ _ _ j packet factor high) norm ?_
  refine eq.eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  exact (mul_pair_congr _ _ _ _ (monic_power_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (coeff_mul_assoc _ _ _ _ _ _ _ packet.andE₂.andE₁ (le_trans Common.one_le_two dim.andE₁) dim.andE₂.andE₁)

#print axioms isogeny_coefficient
#print axioms isogeny_high

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
