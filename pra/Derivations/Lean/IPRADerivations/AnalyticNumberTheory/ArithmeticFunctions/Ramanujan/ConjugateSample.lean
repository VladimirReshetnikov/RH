import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitReflection
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CompactTrace
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootConjugateComplement

/-! # Conjugate power samples at reflected residues

The outer remainder sends the complement of zero back to zero.
This allows any frequency, including multiples of the conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.CharacterRootConjugateComplement (complementary_root_residue conjugateBudget)
open GRH.CharacterRootObservation (rootSample subst_rootSample)
open GRH.CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GRH.TerminalVacuumCyclotomicCompactTrace (powerSample)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P s : PTm n}

theorem power_sample_conjugate (p k t : PTm n)
    (hP : Γ ⊢[PRAAx] le two P) (hs : Γ ⊢[PRAAx] lt s P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (powerSample p P k (monus P s))
      (point (powerSample p P k s)) conjugateBudget (unit t) := by
  have addr : Γ ⊢[PRAAx] rem (k * monus P s) P ≐ rem (monus P (rem (k*s) P)) P :=
    (rem_of_eq (mul_comm k (monus P s))).eqTrans ((UnitReflection.rem_reflect_mul k hP hs).eqTrans
      (rem_of_eq (congrMonus (.eqRefl P) (rem_of_eq (mul_comm s k)))))
  have obs : Γ ⊢[PRAAx] powerSample p P k (monus P s) ≐
      rootSample p P (rem (monus P (rem (k*s) P)) P) := by
    unfold powerSample
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,addr] using [subst_rootSample]
  exact distance_congr obs.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (complementary_root_residue p P (rem (k*s) P) t (le_trans Common.one_le_two hP)
      (le_of_lt (Euler.rem_lt hP _)) hp)

#print axioms power_sample_conjugate

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
