import IPRADerivations.DiophantineNumberTheory.SignedQuotients

/-! # A two-branch parametrization of the integer lattice

The parity of the shifted sum identifies the branch. Signed division by
two then recovers both input coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeParity

open_ipra
open SignedEuclidean (quotient remainder euclidean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "u" => ZT.ofNat one

def lane (odd : Bool) (x : ZT n) := if odd then ZT.ofNat two*x+u else ZT.ofNat two*x
def column (odd : Bool) (x y : ZT n) := if odd then x-y else x-y-u

theorem indices (odd : Bool) (x y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (x+y+column odd x y+u) (lane odd x) ⋏
      ZT.eq (x+y-column odd x y) (lane (!odd) y) := by
  cases odd <;> simp only [column,lane,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] <;>
    exact .andI (by ipra_lc) (by ipra_lc)

def first (i j : ZT n) := quotient (i+j+u) two
def second (i j : ZT n) := i-first i j
def branch (i j : ZT n) := remainder (i+j+u) two
def bit (odd : Bool) : PTm n := if odd then one else zero
def comesFrom (odd : Bool) (i j x y : ZT n) :=
  ZT.eq i (x+y) ⋏ ZT.eq j (column odd x y)

theorem readback (odd : Bool) (i j x y : ZT n)
    (h : Γ ⊢[PRAAx] comesFrom odd i j x y) :
    Γ ⊢[PRAAx] branch i j ≐ bit odd ⋏ ZT.eq (first i j) x ⋏ ZT.eq (second i j) y := by
  let r : PTm n := bit odd
  have lt2 : Γ ⊢[PRAAx] lt r two := by
    cases odd
    · exact Common.one_le_two
    · exact le_refl two
  have eq : Γ ⊢[PRAAx] ZT.eq (i+j+u-ZT.ofNat r) (ZT.ofNat two*x) := by
    cases odd <;> simp only [r,bit,comesFrom,column,Bool.false_eq_true,ite_false,ite_true] at * <;>
      ipra_lc ZT.toZ_eq h.andE₁+ZT.toZ_eq h.andE₂
  have dec := SignedQuotients.div_mod_unique Common.one_le_two lt2 eq
  exact .andI dec.andE₂ (.andI dec.andE₁
    (by ipra_lc [second,first] ZT.toZ_eq h.andE₁ - ZT.toZ_eq dec.andE₁))

private theorem assemble (odd : Bool) (i j : ZT n) (h : Γ ⊢[PRAAx] branch i j ≐ bit odd) :
    Γ ⊢[PRAAx] comesFrom odd i j (first i j) (second i j) := by
  have e := euclidean (Γ := Γ) (i+j+u) two Common.one_le_two
  refine .andI (by ipra_lc [second]) ?_
  cases odd <;> simp only [column,bit,Bool.false_eq_true,ite_true,ite_false] at * <;>
    ipra_lc [first,second,branch] ZT.toZ_eq e.andE₁+natEq h

theorem cover (i j : ZT n) :
    Γ ⊢[PRAAx] comesFrom false i j (first i j) (second i j) ⋎
      comesFrom true i j (first i j) (second i j) := by
  have h := (euclidean (Γ := Γ) (i+j+u) two Common.one_le_two).andE₂
  refine .orE (Order.lt_succ_cases h) (.orI₁ (assemble false i j ?_)) (.orI₂ (assemble true i j Prf.hyp0))
  exact le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _)

#print axioms indices
#print axioms readback
#print axioms cover

end LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeParity

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityInverse
export LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeParity (first second branch bit comesFrom readback cover)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityInverse
