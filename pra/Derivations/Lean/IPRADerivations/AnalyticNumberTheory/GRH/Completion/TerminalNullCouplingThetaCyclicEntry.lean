import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicTensor
import IPRADerivations.Algebra.FiniteSeries.RationalFourierCopies

/-! # Exact rational representatives of all entries of the cyclic Fourier table -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero select_one)
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open Coefficients
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_fourier_entry (p k m t K a h u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le two m) (hh : Γ ⊢[PRAAx] lt h m) (hu : Γ ⊢[PRAAx] lt u t) :
    let q := pw p k
    let M := fourierTable q m (weightedRoot q one one) zero t m (MonicBasis.basis q m one) K a
    Γ ⊢[PRAAx] clearedTable p k one m (rationalFourierEntry m K a h u) (entry (entry M h) u) := by
  intro q M
  let R := weightedRoot q one one
  let Z := MonicBasis.basis q m one
  let j := fourierExponent m K h u
  have pos := le_trans Common.one_le_two hm
  have rel := weighted_root_lt q one m one (le_trans Common.one_le_two hq) pos
  have root := cyclic_packet_root q m hq hm
  have e := (fourier_entry_power q m R zero t m Z K a h u hq pos rel root hh hu).eqTrans
    (scalar_right_congr q m a (MonicBasis.generator_power q m R zero j hq hm rel (rem_lt _ _ pos)))
  change _ ⊢[PRAAx] entry (entry M h) u ≐ _ at e
  ipra_rw [e] using [subst_clearedTable]
  exact cleared_fourier_entry _ _ _ _ _ _ _ hp hq

theorem cyclic_fourier_copy (p k m t K a w i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le two m)
    (hi : Γ ⊢[PRAAx] lt i (w*m)) (hj : Γ ⊢[PRAAx] lt j (t*w)) :
    let q := pw p k
    let M := fourierTable q m (weightedRoot q one one) zero t m (MonicBasis.basis q m one) K a
    Γ ⊢[PRAAx] clearedTable p k one m
      (entry (entry (rationalFourierCopies m t K a w) i) j)
      (entry (entry (copyMatrix q m t m w M) i) j) := by
  intro q M
  have hh := (rectangle_bounds m w i (lt_congr (.eqRefl _) (mul_comm _ _) hi)).andE₁
  have hu := (rectangle_bounds t w j hj).andE₁
  ipra_rw [rational_copies_at m t K a w i j hi hj,copy_matrix_entry q m t m w M i j hi hj]
    using [subst_clearedTable]
  unfold rationalCopyCell
  ipra_cases (eq_or_ne (rem j w) (rem i w)) as [same,other] with [hp,hq,hm,hh,hu]
  · ipra_rw [select_one _ _ _ (eqb_of_eq same),select_one _ _ _ (eqb_of_eq same)]
      using [subst_clearedTable]
    exact cyclic_fourier_entry p k m t K a _ _ hp hq hm hh hu
  · ipra_rw [select_zero _ _ _ (eqb_of_ne other),select_zero _ _ _ (eqb_of_ne other)]
      using [subst_clearedTable]
    exact cleared_zero p k one q m hp

#print axioms cyclic_fourier_entry
#print axioms cyclic_fourier_copy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
