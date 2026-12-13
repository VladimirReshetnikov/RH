import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectQuotient

/-! The two Fourier index changes give a disjoint parametrization of the whole signed lattice. Signed division by two recovers the branch and both parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient remainder euclidean)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open TerminalVacuumSignedPhaseAdd (remainder_nat)
open TerminalVacuumSignedPhaseMod (same_residue)
open TerminalVacuumJacobiSigmaParityIndex (lane column indices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "u" => ZT.ofNat one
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
    cases odd <;> simp only [r,bit,Bool.false_eq_true,if_false,if_true] <;> ipra_le!
  have eq : Γ ⊢[PRAAx] ZT.eq (i+j+u-ZT.ofNat r) (ZT.ofNat two*x) := by
    cases odd <;> simp only [r,bit,comesFrom,column,Bool.false_eq_true,if_false,if_true] at * <;>
      ipra_lc ZT.toZ_eq h.andE₁+ZT.toZ_eq h.andE₂
  have reduced := (div_mod_unique_at (Common.pos_of_one_le' two Common.one_le_two)
    (show Γ ⊢[PRAAx] r ≐ two*zero+r by ipra_ring) lt2).andE₂
  have rem := (same_residue two _ _ _ Common.one_le_two eq).eqTrans ((remainder_nat two r Common.one_le_two).eqTrans reduced)
  have hx : Γ ⊢[PRAAx] ZT.eq (first i j) x := by
    apply integer_cancel two _ _ Common.one_le_two
    ipra_lc [first] ZT.toZ_eq eq-ZT.toZ_eq (euclidean (i+j+u) two Common.one_le_two).andE₁-natEq rem
  exact .andI rem (.andI hx (by ipra_lc [second] ZT.toZ_eq h.andE₁-ZT.toZ_eq hx))

private theorem assemble (odd : Bool) (i j : ZT n) (h : Γ ⊢[PRAAx] branch i j ≐ bit odd) :
    Γ ⊢[PRAAx] comesFrom odd i j (first i j) (second i j) := by
  have e := euclidean (Γ := Γ) (i+j+u) two Common.one_le_two
  refine .andI (by ipra_lc [second]) ?_
  cases odd <;> simp only [column,bit,Bool.false_eq_true,if_true,if_false] at * <;>
    ipra_lc [first,second,branch] ZT.toZ_eq e.andE₁+natEq h

theorem cover (i j : ZT n) :
    Γ ⊢[PRAAx] comesFrom false i j (first i j) (second i j) ⋎
      comesFrom true i j (first i j) (second i j) := by
  have h := euclidean (Γ := Γ) (i+j+u) two Common.one_le_two
  refine .orE (lt_or_le zero (branch i j)) ?_ ?_
  · let Δ := lt zero (branch i j) :: Γ
    have rng : Δ ⊢[PRAAx] lt (branch i j) two := h.andE₂.wk
    have b : Δ ⊢[PRAAx] branch i j ≐ one :=
      le_antisymm (by ipra_le sl rng) Prf.hyp0
    exact .orI₂ (assemble true i j b)
  · exact .orI₁ (assemble false i j (le_antisymm Prf.hyp0 (zero_le _)))

#print axioms readback
#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityInverse
