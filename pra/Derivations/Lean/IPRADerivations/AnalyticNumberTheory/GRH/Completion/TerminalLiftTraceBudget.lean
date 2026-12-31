import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiPowerCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftClassCount
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Foundations.SignedBoxLength

/-! # Trace and principal-level costs of an ordinary lift

The totient bound controls the conductor itself. This makes the
radius of the short matrices polynomial in the cutoff, so their
entries fit in the same bit budget as principal-level residues. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder (binary_length_le_of_le_pow)
open LeanProofs.IPRA.Foundations.DyadicSize (signed_box_length)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem class_budget (X f U c K : PTm n)
    (hx : Γ ⊢[PRAAx] le (PTm.num 6) X)
    (hf : Γ ⊢[PRAAx] le f (pw X (PTm.num 12)))
    (hu : Γ ⊢[PRAAx] le U (pw X (PTm.num 7)))
    (hc : Γ ⊢[PRAAx] le (binaryLength c) (pw X (PTm.num 3)))
    (hk : Γ ⊢[PRAAx] le (binaryLength K) (pw X (PTm.num 3))) :
    Γ ⊢[PRAAx] le (binaryLength c*maximal f U+binaryLength K*indexCost f U) (pw X (PTm.num 30)) := by
  have bits : Γ ⊢[PRAAx] le (PTm.num 4*binaryLength c+two*binaryLength K) (PTm.num 6*pw X (PTm.num 3)) := by
    ipra_le 4*sl hc + 2*sl hk
  have count := Common.mul_le_mul hf (Common.mul_le_mul hu hu)
  have cost : Γ ⊢[PRAAx] le (binaryLength c*maximal f U+binaryLength K*indexCost f U)
      (PTm.num 6*pw X (PTm.num 29)) :=
    le_congr (by unfold maximal indexCost; ipra_ring) (by ipra_pow_eq)
      (Common.mul_le_mul bits count)
  exact le_trans cost (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_right _ hx))

theorem trace_budget (X P U K d b : PTm n)
    (hx : Γ ⊢[PRAAx] le (PTm.num 62501) X)
    (hf : Γ ⊢[PRAAx] le (phi P) (pw X (PTm.num 12)))
    (hu : Γ ⊢[PRAAx] le U (pw X (PTm.num 7)))
    (hk : Γ ⊢[PRAAx] le K (pw two (pw X (PTm.num 3))))
    (hd : Γ ⊢[PRAAx] le d X)
    (hb : Γ ⊢[PRAAx] le b (two*phi P*pw (PTm.num 6*(P*d)*(phi P*U*(phi P*U))) (PTm.num 3))) :
    Γ ⊢[PRAAx] le (binaryLength (succ (b+b))*maximal (phi P) U+
      binaryLength K*indexCost (phi P) U) (pw X (PTm.num 30)) := by
  have h₂ : Γ ⊢[PRAAx] le two X := le_trans (by ipra_le!) hx
  have h₆ : Γ ⊢[PRAAx] le (PTm.num 6) X := le_trans (by ipra_le!) hx
  have hp := Totient.modulus_le_power h₂ hf
  have dim := Common.mul_le_mul hf hu
  have height := Common.mul_le_mul (Common.mul_le_mul h₆ (Common.mul_le_mul hp hd))
    (Common.mul_le_mul dim dim)
  have radius : Γ ⊢[PRAAx] le b (pw X (PTm.num 208)) :=
    le_trans hb (le_congr (.eqRefl _) (by ipra_pow_eq)
      (Common.mul_le_mul (Common.mul_le_mul h₂ hf) (pw_le_pw (PTm.num 3) height)))
  have small := signed_box_length (le_trans (by ipra_le!) h₆) radius
  refine class_budget X (phi P) U _ K h₆ hf hu (le_trans small ?_)
    (binary_length_le_of_le_pow _ _ hk)
  have room : Γ ⊢[PRAAx] le (succ (PTm.num 208)) X := le_trans (by ipra_le!) hx
  exact le_trans (le_congr (.eqRefl _) (Common.pw_two X).eqSymm (mul_le_mul_left X room))
    (pw_le_pw_exp (le_trans Common.one_le_two h₂) (by ipra_le!))

#print axioms class_budget
#print axioms trace_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
