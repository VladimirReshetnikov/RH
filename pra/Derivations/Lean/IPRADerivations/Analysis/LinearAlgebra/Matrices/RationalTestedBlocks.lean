import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCaps
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTests

/-! # Assembling locally tested bases by block sums

Both bases keep full column rank. The columns inherit their common
length bound, and the assembled test values remain integral at the
same prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalIndependentColumns (columnCap subst_columnCap)
open RationalMatrixAlgebra (matMul subst_matMul integralRect subst_integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tested (p G V F m a : PTm n) :=
  fullColumns V m m ⋏ fullColumns F m m ⋏ columnCap G V m m a ⋏
    integralRect p (matMul F V m m m) m m

def allTested (p G V F m r a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    tested (Syn.shift p) (entry (Syn.shift G) (var 0)) (entry (Syn.shift V) (var 0))
      (entry (Syn.shift F) (var 0)) (Syn.shift m) (Syn.shift a))

ipra_subst tested [subst_fullColumns,subst_columnCap,subst_integralRect,subst_matMul]
ipra_subst allTested [Syn.shift_subst,Syn.subst_shift,subst_tested,subst_entry]

theorem allTested_at {p G V F m r a i : PTm n} (h : Γ ⊢[PRAAx] allTested p G V F m r a)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] tested p (entry G i) (entry V i) (entry F i) m a := by
  ipra_elim h at i with [hi] using [allTested,subst_tested,subst_entry]

theorem tested_blocks {p G V F m r a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] allTested p G V F m r a) :
    Γ ⊢[PRAAx] tested p (blockBases G m r) (blockBases V m r) (blockBases F m r) (r*m) a := by
  refine .andI (full_block_bases ?_) (.andI (full_block_bases ?_)
    (.andI (column_cap_bases ?_) (integral_block_bases hp ?_)))
  · ipra_enter [hi]
    exact (h.allOpen.wk.impE hi).andE₁
  · ipra_enter [hi]
    exact (h.allOpen.wk.impE hi).andE₂.andE₁
  · ipra_enter [hi]
    exact (h.allOpen.wk.impE hi).andE₂.andE₂.andE₁
  · ipra_enter [hi]
    exact (h.allOpen.wk.impE hi).andE₂.andE₂.andE₂

#print axioms tested_blocks

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
