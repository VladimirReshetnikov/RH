import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberInverse

/-! # Cyclic permutations with a computed length and displacement

Both programs can read a parameter independent of the index. The
displacement can exceed the period. An index in range supplies the
positivity needed for modular arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalCyclicShift

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open private index inverse_at from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalCyclicShift

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L A : PTm 2} {N a i u : PTm n}

def advance (N a i : PTm n) := rem (a+i) N
def retreat (N a i : PTm n) := rem (monus N (rem a N)+i) N

ipra_subst advance [rem]
ipra_subst retreat [rem,PTm.subst_monus]

def forward (L A : PTm 2) : PTm 2 := advance (inst2 L zero (var 1)) (inst2 A zero (var 1)) (var 0)
def backward (L A : PTm 2) : PTm 2 := retreat (inst2 L zero (var 1)) (inst2 A zero (var 1)) (var 0)

theorem forward_at (L A : PTm 2) (i u : PTm n) :
    inst2 (forward L A) i u = advance (inst2 L zero u) (inst2 A zero u) i := by
  change Syn.subst ![i,u] (forward L A) = _
  simp only [forward,subst_advance,subst_inst2,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem backward_at (L A : PTm 2) (i u : PTm n) :
    inst2 (backward L A) i u = retreat (inst2 L zero u) (inst2 A zero u) i := by
  change Syn.subst ![i,u] (backward L A) = _
  simp only [backward,subst_retreat,subst_inst2,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem cyclic_step (a : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (advance N a i) N ⋏ (retreat N a (advance N a i) ≐ i) := by
  have pos := le_trans (Common.one_le_succ _) hi
  have hn := Common.pos_of_one_le pos
  have ha : Γ ⊢[PRAAx] lt (rem a N) N := (div_mod_at hn).andE₂
  have e : Γ ⊢[PRAAx] advance N a i ≐ advance N (rem a N) i :=
    rem_add_congr hn (Division.rem_idempotent hn).eqSymm (.eqRefl _)
  refine .andI (div_mod_at hn).andE₂ ?_
  ipra_rw [e] using [subst_retreat]
  exact inverse_at false N (rem a N) i pos (le_of_lt ha) hi

theorem program_step (A : PTm 2) (length : Γ ⊢[PRAAx] inst2 L zero u ≐ N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let j := inst2 (forward L A) i u
    Γ ⊢[PRAAx] lt j N ⋏ (inst2 (backward L A) j u ≐ i) := by
  simp only [backward_at,forward_at]
  ipra_rw [length] using [subst_retreat,subst_advance]
  exact cyclic_step _ hi

#print axioms cyclic_step
#print axioms program_step

end LeanProofs.IPRA.Analysis.RationalCyclicShift
