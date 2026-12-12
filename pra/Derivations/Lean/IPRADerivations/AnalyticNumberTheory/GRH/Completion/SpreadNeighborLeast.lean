import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRankWeights

/-! Replace an ambient candidate by its first isometric candidate.
The comparison uses the actual finite isometry counts. The proof
of least-representative invariance constructs transition matrices
by composition through a common target. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborIsometryList (size subst_size selected coverage)
open SpreadNeighborIntegralProduct (through)
open SpreadNeighborLattice (isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def related (A : Program) (x s t : PTm n) :=
  le one (size A.base.forms (inst1 A.params.forms x) (inst1 A.base.size x) (inst1 A.params.limit x)
    (pairT s x) (pairT t x))

def test (A : Program) : PTm 2 :=
  let x := sndT (var 1)
  monus one (size A.base.forms (inst1 A.params.forms x) (inst1 A.base.size x) (inst1 A.params.limit x)
    (pairT (var 0) x) (var 1))

def first (A : Program) (x t : PTm n) := Search.mu A.test (inst1 A.counts x) (pairT t x)

ipra_subst related [subst_size,subst_inst1]
ipra_subst first [Search.mu,subst_inst1]

variable {A : Program} {x s t u X Y : PTm n}

theorem checked_at (h : Γ ⊢[PRAAx] A.level x) (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts x)) :
    Γ ⊢[PRAAx] A.checked t x := by
  ipra_elim h at t with [ht] using [subst_checked]

theorem realizes (h : Γ ⊢[PRAAx] A.level x)
    (hs : Γ ⊢[PRAAx] lt s (inst1 A.counts x)) (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts x))
    (g : Γ ⊢[PRAAx] isometry A.base.forms (inst1 A.params.forms x) (inst1 A.base.size x)
      (pairT s x) (pairT t x) X Y) : Γ ⊢[PRAAx] A.related x s t := by
  have a := checked_at h hs
  have b := checked_at h ht
  exact le_trans (Common.one_le_succ _) (coverage a.andE₁ a.andE₂.andE₁ b.andE₂.andE₁ g).andE₁

theorem refl (h : Γ ⊢[PRAAx] A.level x) (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts x)) :
    Γ ⊢[PRAAx] A.related x t t := by
  have a := (checked_at h ht).andE₂
  exact realizes h ht ht (SpreadNeighborIdentity.self a.andE₁.andE₂.andE₂.andE₁ a.andE₂)

theorem join (h : Γ ⊢[PRAAx] A.level x)
    (hs : Γ ⊢[PRAAx] lt s (inst1 A.counts x)) (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts x))
    (a : Γ ⊢[PRAAx] A.related x s u) (b : Γ ⊢[PRAAx] A.related x t u) :
    Γ ⊢[PRAAx] A.related x s t :=
  realizes h hs ht (through (selected (r := zero) a).andE₂ (selected (r := zero) b).andE₂)

theorem test_at (A : Program) (x s t : PTm n) :
    Γ ⊢[PRAAx] inst2 A.test s (pairT t x) ≐
      monus one (size A.base.forms (inst1 A.params.forms x) (inst1 A.base.size x)
        (inst1 A.params.limit x) (pairT s x) (pairT t x)) := by
  ipra_eval [test,subst_size,subst_inst1]

theorem least (hs : Γ ⊢[PRAAx] lt s (inst1 A.counts x))
    (a : Γ ⊢[PRAAx] A.related x s t) :
    Γ ⊢[PRAAx] lt (A.first x t) (inst1 A.counts x) ⋏ A.related x (A.first x t) t ⋏
      le (A.first x t) s := by
  have e := Search.search_found (f := A.test) ((test_at _ _ _ _).eqTrans a) hs
  exact .andI e.andE₁ (.andI ((test_at _ _ _ _).eqSymm.eqTrans e.andE₂.andE₁) e.andE₂.andE₂)

theorem earlier (h : Γ ⊢[PRAAx] A.level x)
    (hs : Γ ⊢[PRAAx] lt s (inst1 A.counts x)) (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts x))
    (a : Γ ⊢[PRAAx] A.related x s t) : Γ ⊢[PRAAx] le (A.first x s) (A.first x t) := by
  have b := least ht (refl h ht)
  exact (least b.andE₁ (join h b.andE₁ hs b.andE₂.andE₁ a)).andE₂.andE₂

theorem invariant (h : Γ ⊢[PRAAx] A.level x)
    (hs : Γ ⊢[PRAAx] lt s (inst1 A.counts x)) (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts x))
    (a : Γ ⊢[PRAAx] A.related x s t) : Γ ⊢[PRAAx] A.first x s ≐ A.first x t :=
  le_antisymm (earlier h hs ht a) (earlier h ht hs (join h ht hs (refl h ht) a))

#print axioms invariant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
