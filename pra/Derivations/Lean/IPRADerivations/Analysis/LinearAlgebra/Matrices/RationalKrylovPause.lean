import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKrylov
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCount
import IPRADerivations.Core.Search

/-! # Finding the first dependent Krylov column over a field

Test whether the first i+1 block columns have at most i pivots.
A miss at the preceding index certifies full rank of the prefix
before the first hit. The cutoff can come from a known relation
or from a dimension bound on an invariant subspace. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockRank (count subst_count count_dimensions fixes_of_count_le)
open RationalMatrixAlgebra
open RationalTensorPower (span subst_span combined_fixes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a T V m h d : PTm n}

def size (T V m h i : PTm n) := count (orbit T V (m*h) h i) m i h
ipra_subst size [subst_count,subst_orbit]

private def trial : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  monus (size (fstT u) (sndT u) (fstT v) (sndT v) (succ (var 0))) (var 0)

private theorem trial_at (T V m h i : PTm n) :
    Γ ⊢[PRAAx] inst2 trial i (pairT (pairT T V) (pairT m h)) ≐
      monus (size T V m h (succ i)) i := by
  ipra_eval! [trial,subst_size]

def degree (T V m h d : PTm n) :=
  Search.mu trial (succ d) (pairT (pairT T V) (pairT m h))

ipra_subst degree [Search.mu,subst_ap2,subst_pairT]

theorem degree_le_size (T V m h d : PTm n) :
    let s := degree T V m h d
    Γ ⊢[PRAAx] le s (size T V m h s) := by
  intro s
  refine .orE (zero_or_succ s) (Common.le_of_eq_zero Prf.hyp0) ?_
  have hs : (s ≐ succ (pred s)) :: Γ ⊢[PRAAx] s ≐ succ (pred s) := Prf.hyp0
  have miss := Search.search_minimal (f := trial) (N := succ d)
    (x := pairT (pairT T V) (pairT m h)) (i := pred s) (Common.pred_lt hs)
  ipra_rw [hs] using [subst_size]
  refine .orE (lt_or_le (pred s) (size T V m h (succ (pred s)))) Prf.hyp0 ?_
  exact .botE _ (miss.wk.impE ((trial_at T V m h (pred s)).eqTrans Prf.hyp0))

theorem degree_spec (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (cap : Γ ⊢[PRAAx] le (size T V m h (succ d)) d) :
    let s := degree T V m h d
    Γ ⊢[PRAAx] le s d ⋏ (size T V m h s ≐ s) ⋏ le (size T V m h (succ s)) s := by
  intro s
  have hit := Search.search_found (f := trial) (N := succ d)
    (x := pairT (pairT T V) (pairT m h)) (i := d) ((trial_at T V m h d).eqTrans cap)
    (le_refl (succ d))
  have upper := (count_dimensions hh field
    (orbit_block s (isRatField_comm field).andE₁ ht hv)).andE₂
  exact .andI hit.andE₂.andE₂ (.andI (le_antisymm upper (degree_le_size T V m h d))
    ((trial_at T V m h s).eqSymm.eqTrans hit.andE₂.andE₁))

theorem prefix_inclusion (T V b h s : PTm n) :
    let X := orbit T V b h s
    let P := span (orbit T V b h (succ s)) b (succ s*h)
    Γ ⊢[PRAAx] matEq (matMul P X b b (s*h)) X b (s*h) := by
  ipra_rw [orbit_succ,succ_mul] using [subst_matEq,subst_matMul,subst_span]
  exact (combined_fixes _ _ _ _ _).andE₁

theorem degree_fixes (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (cap : Γ ⊢[PRAAx] le (size T V m h (succ d)) d) :
    let s := degree T V m h d
    let X := orbit T V (m*h) h s
    let Y := orbit T V (m*h) h (succ s)
    Γ ⊢[PRAAx] matEq (matMul (span X (m*h) (s*h)) Y (m*h) (m*h) (succ s*h))
      Y (m*h) (succ s*h) := by
  intro s X Y
  have hit := (degree_spec hh field ht hv cap).andE₂
  have mem := fun i => orbit_block i (isRatField_comm field).andE₁ ht hv
  exact fixes_of_count_le field (mem (succ s)) (mem s) (prefix_inclusion T V (m*h) h s)
    (le_congr (.eqRefl _) hit.andE₁.eqSymm hit.andE₂)

#print axioms degree_le_size
#print axioms degree_spec
#print axioms prefix_inclusion
#print axioms degree_fixes

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
