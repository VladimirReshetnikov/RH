import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairWitness
import IPRADerivations.Combinatorics.WeightedTests.SpreadMixedProgram
import IPRADerivations.Combinatorics.WeightedTests.SpreadSameProgram

/-! # Reading the size tests of the two pair programs -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
  (mixedProgram mixedData mixed_u_at mixed_v_at sameProgram sameData sameProgram_at)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {T rank : PTm 2} {config : PTm 1}
variable {w x b m M W I A v H Z s P G e L Y t : PTm n}

theorem mixed_size (d : PTm 2)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b m M (W*I) (W*A) v)
    (low : Γ ⊢[PRAAx] (inst2 rank w x ≐ zero) ⟶
      sizeTest H Z s P G (pw (pw b m) (num 4)) (pw b m) (W*I*inst2 T w x))
    (high : Γ ⊢[PRAAx] le one (inst2 rank w x) ⟶
      sizeTest H Z s P G v (pw b m) (W*A*inst2 T w x)) :
    let r := mixedProgram d T rank config
    Γ ⊢[PRAAx] sizeTest H Z s P G (inst2 r.v w x) (pw b m) (inst2 r.u w x) := by
  dsimp only
  ipra_rw [mixed_v_at d T rank w cfg,mixed_u_at d T rank w cfg] using [subst_sizeTest]
  ipra_rcases eq_or_ne (inst2 rank w x) zero as hz | hn with [low,high]
  · ipra_rw* [sel_one (eqb_of_eq hz)] using [subst_sizeTest]
    exact low.impE hz
  · ipra_rw* [sel_zero (eqb_of_ne hn)] using [subst_sizeTest]
    exact high.impE (OrderTactics.one_le_of_ne_zero hn)

theorem same_size (d : PTm 2)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ sameData e L (W*Y))
    (test : Γ ⊢[PRAAx] sizeTest H Z s P G L t (W*Y*inst2 T w x)) :
    let r := sameProgram d T config
    Γ ⊢[PRAAx] sizeTest H Z s P G (inst2 r.v w x) t (inst2 r.u w x) := by
  have read := (sameProgram_at d T w cfg).andE₂.andE₂
  dsimp only
  ipra_rw [read.andE₂,read.andE₁] using [subst_sizeTest]
  exact test

#print axioms mixed_size
#print axioms same_size

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
