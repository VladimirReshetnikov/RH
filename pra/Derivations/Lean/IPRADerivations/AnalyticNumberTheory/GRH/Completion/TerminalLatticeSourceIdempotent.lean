import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceEulerRank

/-! Canonicalizing a coefficient list twice gives the same literal
code. Thus the common grid can start with a canonical modulus
without adding an assumption on the original coefficient list. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open RationalArithmetic (recode_guard guard_congr)
open RationalNormalForm (normalize_fixed_point)
open TerminalLatticeCyclic (normalized normalized_at subst_normalized)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_idempotent (F m : PTm n) :
    Γ ⊢[PRAAx] normalized (normalized F m) m ≐ normalized F m := by
  apply sequences_equal_of_entries
  ipra_enter [hi] using [subst_normalized]
  ipra_scope i sh Δ shifting [F,m]
  refine (normalized_at (normalized F' m') m' i hi).eqTrans ?_
  exact normalize_fixed_point _ (guard_congr (normalized_at F' m' i hi) (recode_guard _))

theorem canonical_input (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    let P := normalized F m
    Γ ⊢[PRAAx] (le one m ⋏ integers P m ⋏ TerminalEulerRank.test P m) ⋏ normalized P m ≐ P :=
  .andI (normalized_input F m hm int rank) (normalized_idempotent F m)

#print axioms normalized_idempotent
#print axioms canonical_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
