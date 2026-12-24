import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceRecurrence
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.InterlacedSigns

/-! # A signed difference table for products of affine terms

Read order j at the paired parameter ⟨i,y⟩. The number k of factors
and the permitted degree d can depend on y. No bound on i is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RowVariation (entry differences)

def table (A B : ZT 2) (d k : PTm 1) : ZT 2 :=
  let y := sndT (var 1)
  D A B (inst1 d y) (inst1 k y) (var 0) (fstT (var 1)) y

theorem table_entry {n : ℕ} {Γ : List (Fm PTm n)} (A B : ZT 2) (d k : PTm 1) (j i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (entry (table A B d k) j (pairT i y))
      (D A B (inst1 d y) (inst1 k y) j i y) := by
  change Γ ⊢[PRAAx] ZT.eq ((table A B d k).subst ![j,pairT i y]) _
  simp only [table,subst_D,subst_inst1,subst_sndT,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair i y,snd_pair i y] using [subst_D,subst_inst1]
  exact .eqRefl _

theorem at_position {Γ : List (Fm PTm 1)} (A B : ZT 2) (d k j i : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq (entry (table A B d k) j (pairT i (var 0))) (D A B d k j i (var 0)) := by
  simpa only [inst1_var] using table_entry (Γ := Γ) A B d k j i (var 0)

theorem table_differences {M : PRAModel} {x : M.V} {k d : PTm 1} (A B : ZT 2) (N : PTm 1)
    (hk : le k d ∈ theory M x) : differences M x (table A B d k) d N := by
  intro i _
  constructor
  · ipra_derive [hk]
    ipra_zlc at_position A B d k d i + constant_top A B d k i (var 0) hk -
      at_position A B d k d (succ i)
  · intro j hj
    ipra_derive [hj]
    ipra_zlc at_position A B d k j (succ i) + step A B d k j i (var 0) (le_of_lt hj) -
      at_position A B d k j i - at_position A B d k (succ j) i

#print axioms table_entry
#print axioms at_position
#print axioms table_differences

end LeanProofs.IPRA.Analysis.AffineDifference
