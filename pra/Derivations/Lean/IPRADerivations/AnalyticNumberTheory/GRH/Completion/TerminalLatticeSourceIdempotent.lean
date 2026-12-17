import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceEulerRank

/-! Canonicalizing a coefficient list twice gives the same literal
code. Thus the common grid can start with a canonical modulus
without adding an assumption on the original coefficient list. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeCyclic (normalized)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding (normalized_idempotent)

theorem canonical_input (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    let P := normalized F m
    Γ ⊢[PRAAx] (le one m ⋏ integers P m ⋏ TerminalEulerRank.test P m) ⋏ normalized P m ≐ P :=
  .andI (normalized_input F m hm int rank) (normalized_idempotent F m)

#print axioms normalized_idempotent
#print axioms canonical_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
