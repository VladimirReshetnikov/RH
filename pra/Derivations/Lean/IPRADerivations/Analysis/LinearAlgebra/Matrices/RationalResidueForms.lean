import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidueMinors
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueShift
import IPRADerivations.Combinatorics.WeightedTests.SpreadPivotKernel

/-! # Count the kernels of the leading blocks by lines and translations

The test searches for a normalized line in the kernel. Each linear form
is either zero or admits a tiling by translates of its zero set.
The two stabilizer refinements are tested only on nonzero pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueLine (balanced)
open LeanProofs.IPRA.Combinatorics.WeightedTests (formFamily subst_formFamily forms_of_shift)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot (stableRows subst_stableRows searched_drop bad)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueMean (array)

structure KernelWitness where
  readPrime : PTm 2
  value : PTm 2
  modulus : PTm 2
  shift : PTm 2
  undo : PTm 2

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace KernelWitness

def atVector (W : KernelWitness) (p f rank a e D X Y K : PTm 2)
    (I G M N q u z i t j : PTm n) :=
  formFamily (array D X Y) K W.value W.modulus W.shift W.undo G M q (pairT j t) ⋏
    Fm.all (lt (var 0) (Syn.shift M) ⟶ refinements p f rank a e D X Y (Syn.shift I)
      (Syn.shift G) (Syn.shift N) (Syn.shift q) (Syn.shift u)
      (Syn.shift z) (Syn.shift i) (Syn.shift t) (Syn.shift j) (var 0))

def block (W : KernelWitness) (p f rank a e D X Y K : PTm 2)
    (I G q r u z i t l : PTm n) :=
  stableRows K G q l (pairT l t) ⋏
    Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift l)) ⟶
      W.atVector p f rank a e D X Y K (Syn.shift I) (Syn.shift G) (pw (Syn.shift q) (Syn.shift l))
        (pw (Syn.shift q) (Syn.shift r)) (Syn.shift q) (Syn.shift u) (Syn.shift z) (Syn.shift i)
        (pairT (Syn.shift l) (Syn.shift t)) (var 0))

def blocks (W : KernelWitness) (p f rank a e D X Y K : PTm 2)
    (I G q M r u z i t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ W.block p f rank a e D X Y K
    (Syn.shift I) (Syn.shift G) (Syn.shift q) (Syn.shift r) (Syn.shift u)
    (Syn.shift z) (Syn.shift i) (Syn.shift t) (var 0))

ipra_subst atVector [Syn.subst_shift,Syn.shift_subst]
ipra_subst block [Syn.subst_shift,Syn.shift_subst]
ipra_subst blocks [Syn.subst_shift,Syn.shift_subst]

end KernelWitness

theorem minor_of_block {W : KernelWitness} {p f rank a e D X Y K : PTm 2}
    {I G q r u z i t l : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (read : Γ ⊢[PRAAx] inst2 W.readPrime zero t ≐ q)
    (row : Γ ⊢[PRAAx] W.block p f rank a e D X Y K I G q r u z i t l) :
    Γ ⊢[PRAAx] minor p f rank a e D X Y K (bad K W.readPrime) I G q r u z i t l := by
  refine .andI (searched_drop read hq row.andE₁) ?_
  ipra_enter [hj] with [hq] using [subst_sample]
  have v := row.andE₂.allOpen.wk.impE hj
  exact .andI (balanced _ _ _ _ _ _ _ _ _ hq (forms_of_shift hq v.andE₁)) v.andE₂

theorem minors_of_forms {W : KernelWitness} {p f rank a e D X Y K : PTm 2}
    {I G q M r u z i t : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (read : Γ ⊢[PRAAx] inst2 W.readPrime zero t ≐ q)
    (h : Γ ⊢[PRAAx] W.blocks p f rank a e D X Y K I G q M r u z i t) :
    Γ ⊢[PRAAx] minors p f rank a e D X Y K (bad K W.readPrime) I G q M r u z i t := by
  unfold minors
  ipra_enter [hl] with [hq,read] using [subst_minor,subst_inst2]
  exact minor_of_block hq read (h.allOpen.wk.impE hl)

#print axioms minors_of_forms

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
