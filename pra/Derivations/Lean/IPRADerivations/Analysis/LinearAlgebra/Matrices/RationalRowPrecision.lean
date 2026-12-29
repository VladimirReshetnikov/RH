import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAnnihilationScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows

/-! # Exact membership from an approximate row factorization

Given a target D and row test S, compute one positive denominator
from D and the kernel of S. An approximation from the row space
within this reciprocal already proves membership of D itself.
The argument also applies to rectangular and rank deficient tests. -/

set_option autoImplicit false
set_option maxHeartbeats 785000
set_option maxRecDepth 18900

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S D G k m r T : PTm n}

def rowScale (S D k m r : PTm n) := annihilationScale D (kernel S k m) r m m

ipra_subst rowScale [subst_annihilationScale,subst_kernel]

theorem rowScale_pos (S D k m r : PTm n) : Γ ⊢[PRAAx] le one (rowScale S D k m r) :=
  Common.one_le_succ _

theorem inRows_of_small_error (h : Γ ⊢[PRAAx] inRows S G k m r)
    (ht : Γ ⊢[PRAAx] le (rowScale S D k m r) T)
    (he : Γ ⊢[PRAAx] smallEntries (matSub D G r m) r m one T) :
    Γ ⊢[PRAAx] inRows S D k m r :=
  factor_zero (annihilate_of_small_error (rows_kill h (kernel_zero S k m)) ht he)

theorem inRows_at_scale (h : Γ ⊢[PRAAx] inRows S G k m r)
    (he : Γ ⊢[PRAAx] smallEntries (matSub D G r m) r m one (rowScale S D k m r)) :
    Γ ⊢[PRAAx] inRows S D k m r :=
  inRows_of_small_error h (le_refl _) he

def nearRows (S D k m r T : PTm n) :=
  Fm.ex (inRows (Syn.shift S) (var 0) (Syn.shift k) (Syn.shift m) (Syn.shift r) ⋏
    smallEntries (matSub (Syn.shift D) (var 0) (Syn.shift r) (Syn.shift m))
      (Syn.shift r) (Syn.shift m) one (Syn.shift T))

ipra_subst nearRows [Syn.shift_subst,Syn.subst_shift,subst_inRows,subst_smallEntries,subst_matSub]

theorem inRows_of_nearRows (h : Γ ⊢[PRAAx] nearRows S D k m r (rowScale S D k m r)) :
    Γ ⊢[PRAAx] inRows S D k m r := by
  unfold nearRows at h
  ipra_rcases h as ⟨w⟩ using [subst_inRows,subst_smallEntries,subst_matSub,subst_rowScale]
  exact inRows_at_scale w.andE₁ w.andE₂

#print axioms rowScale_pos
#print axioms inRows_of_small_error
#print axioms inRows_at_scale
#print axioms inRows_of_nearRows

end LeanProofs.IPRA.Analysis.RationalInnerInverse
