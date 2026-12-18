import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.CoprimeMask
import IPRADerivations.Core.Division

/-! # Arithmetic Ramanujan sums

For the divisor d of P, a full cycle of length F = P/d contributes
F when F divides the frequency and zero otherwise. The two Möbius
signs give a signed integer by bounded natural sums. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCycle

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amount (F k : PTm n) := F*eqb (rem k F) zero

ipra_subst amount

theorem fitting_divisor (P d : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hd : Γ ⊢[PRAAx] le one d) (divides : Γ ⊢[PRAAx] rem P d ≐ zero) :
    let F := quo P d
    Γ ⊢[PRAAx] le one F ⋏ le F P ⋏ P ≐ d*F := by
  intro F
  have pos := Common.pos_of_one_le hd
  have size := (div_mod_at (x := P) pos).andE₁.eqTrans
    ((congrAdd (.eqRefl (d*F)) divides).eqTrans (add_zero (d*F)))
  have small := Division.quo_le_self (x := P) pos
  have nonzero : Γ ⊢[PRAAx] le one F := by
    refine .orE (zero_or_succ F) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
    have empty := size.wk.eqTrans ((congrMul (.eqRefl d) Prf.hyp0).eqTrans (mul_zero d))
    exact .botE _ (lt_zero_absurd _ (le_congr (.eqRefl _) empty hP.wk))
  exact .andI nonzero (.andI small size)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCycle

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN mu_parts_le_one)
open LeanProofs.IPRA.Signum (sg sg_zero)
open JacobiCoprimeMobius (coefficient subst_coefficient positiveMobius negativeMobius)
open TerminalVacuumRamanujanCycle (amount subst_amount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mobius (positive : Bool) : PTm 2 := if positive then positiveMobius else negativeMobius

def contribution (positive : Bool) (P k d : PTm n) := coefficient (mobius positive) P d * amount (quo P d) k

def partBody (positive : Bool) : PTm 2 :=
  contribution positive (fstT (var 1)) (sndT (var 1)) (var 0)

def part (positive : Bool) (P k : PTm n) := ap2 (sumF (partBody positive)) (succ P) (pairT P k)

def signed (P k : PTm n) : ZT n := ⟨part true P k,part false P k⟩

ipra_subst contribution [subst_coefficient,subst_amount]
ipra_subst part
ipra_subst signed [ZT.subst,subst_part]

/-- Read the exact integer term of either Möbius fold. -/
theorem part_at (side : Bool) (P k d : PTm n) :
    Γ ⊢[PRAAx] inst2 (partBody side) d (pairT P k) ≐ contribution side P k d := by
  ipra_eval [partBody,subst_contribution]

theorem coefficient_cap (side : Bool) (P d : PTm n) :
    Γ ⊢[PRAAx] le (coefficient (mobius side) P d) one := by
  have cap := mu_parts_le_one (Γ := Γ) (succ P) d
  have mask := Common.mul_le_mul (Γ := Γ) (Common.sg_le_one d) (Common.eqb_le_one (rem P d) zero)
  have bound : Γ ⊢[PRAAx] le (inst2 (mobius side) d (succ P)) one := by
    cases side
    · have read : Γ ⊢[PRAAx] inst2 (mobius false) d (succ P) ≐ muN (succ P) d := by
        simpa [mobius,negativeMobius,inst2] using (Prf.eqRefl (Γ := Γ) (Ax := PRAAx) (muN (succ P) d))
      exact le_congr read.eqSymm (.eqRefl one) (le_trans (le_add_left _ _) cap)
    · have read : Γ ⊢[PRAAx] inst2 (mobius true) d (succ P) ≐ muP (succ P) d := by
        simpa [mobius,positiveMobius,inst2] using (Prf.eqRefl (Γ := Γ) (Ax := PRAAx) (muP (succ P) d))
      exact le_congr read.eqSymm (.eqRefl one) (le_trans (le_add_right _ _) cap)
  unfold coefficient
  exact le_congr (.eqRefl _) ((Common.mul_one_right (one*one)).eqTrans (one_mul one))
    (Common.mul_le_mul mask bound)

theorem coefficient_zero_index (side : Bool) (P d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ zero) :
    Γ ⊢[PRAAx] coefficient (mobius side) P d ≐ zero := by
  unfold coefficient
  have zeroMask := (congrMul ((Common.congrSg hd).eqTrans sg_zero) (.eqRefl (eqb (rem P d) zero))).eqTrans
    (zero_mul _)
  exact (congrMul zeroMask (.eqRefl _)).eqTrans (zero_mul _)

theorem coefficient_nondivisor (side : Bool) (P d : PTm n) (hd : Γ ⊢[PRAAx] neg (rem P d ≐ zero)) :
    Γ ⊢[PRAAx] coefficient (mobius side) P d ≐ zero := by
  unfold coefficient
  have zeroMask := (congrMul (.eqRefl (LeanProofs.IPRA.Signum.sg d)) (eqb_of_ne hd)).eqTrans (mul_zero _)
  exact (congrMul zeroMask (.eqRefl _)).eqTrans (zero_mul _)

#print axioms part_at
#print axioms coefficient_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanTrace

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

export GRH.TerminalVacuumRamanujanCycle (amount subst_amount fitting_divisor)
export GRH.TerminalVacuumRamanujanTrace (mobius contribution partBody part signed subst_contribution
  subst_part subst_signed part_at coefficient_cap coefficient_zero_index coefficient_nondivisor)

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
