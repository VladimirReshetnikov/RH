import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidueMinors
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueHomogeneous
import IPRADerivations.Combinatorics.WeightedTests.SpreadResiduePermute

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
open LeanProofs.IPRA.Combinatorics.WeightedTests
open ResiduePivot (homogeneous subst_homogeneous homogeneous_drop bad linearRows subst_linearRows directions_of_linear)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueMean (array)

structure KernelWitness where
  readPrime : PTm 2
  value : PTm 2

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace KernelWitness

def kernel (W : KernelWitness) := zeroKernel W.value W.readPrime

def atVector (W : KernelWitness) (p f rank a e D X Y : PTm 2)
    (I G M N q u z i l t j : PTm n) :=
  linearRows (array D X Y) W.value G q j l t ⋏
    Fm.all (lt (var 0) (Syn.shift M) ⟶ refinements p f rank a e D X Y (Syn.shift I)
      (Syn.shift G) (Syn.shift N) (Syn.shift q) (Syn.shift u)
      (Syn.shift z) (Syn.shift i) (pairT (Syn.shift l) (Syn.shift t)) (Syn.shift j) (var 0))

def block (W : KernelWitness) (p f rank a e D X Y : PTm 2)
    (I G q r u z i t l : PTm n) :=
  homogeneous W.value G q l t ⋏
    Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift l)) ⟶
      W.atVector p f rank a e D X Y (Syn.shift I) (Syn.shift G) (pw (Syn.shift q) (Syn.shift l))
        (pw (Syn.shift q) (Syn.shift r)) (Syn.shift q) (Syn.shift u) (Syn.shift z) (Syn.shift i)
        (Syn.shift l) (Syn.shift t) (var 0))

def blocks (W : KernelWitness) (p f rank a e D X Y : PTm 2)
    (I G q M r u z i t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ W.block p f rank a e D X Y
    (Syn.shift I) (Syn.shift G) (Syn.shift q) (Syn.shift r) (Syn.shift u)
    (Syn.shift z) (Syn.shift i) (Syn.shift t) (var 0))

ipra_subst atVector [Syn.subst_shift,Syn.shift_subst]
ipra_subst block [Syn.subst_shift,Syn.shift_subst]
ipra_subst blocks [Syn.subst_shift,Syn.shift_subst]

end KernelWitness

theorem minor_of_block {W : KernelWitness} {p f rank a e D X Y : PTm 2}
    {I G q r u z i t l : PTm n}
    (hp : Γ ⊢[PRAAx] prime q) (read : Γ ⊢[PRAAx] inst2 W.readPrime zero t ≐ q)
    (row : Γ ⊢[PRAAx] W.block p f rank a e D X Y I G q r u z i t l) :
    Γ ⊢[PRAAx] minor p f rank a e D X Y W.kernel (bad W.kernel W.readPrime) I G q r u z i t l := by
  have hq := le_trans Common.one_le_two hp.andE₁
  refine .andI (homogeneous_drop read hq row.andE₁) ?_
  ipra_enter [hj] with [hp,hq,read] using [subst_prime,subst_sample,subst_inst2]
  have v := row.andE₂.allOpen.wk.impE hj
  have d := formFamily_of_directions (directions_of_linear hp read v.andE₁)
  ipra_rw [read] at d using [subst_formFamily]
  refine .andI (balanced _ _ _ _ _ _ _ _ _ hq (forms_of_shift hq d)) ?_
  simp only [Syn.shift,subst_pairT]
  exact v.andE₂

theorem minors_of_forms {W : KernelWitness} {p f rank a e D X Y : PTm 2}
    {I G q M r u z i t : PTm n}
    (hp : Γ ⊢[PRAAx] prime q) (read : Γ ⊢[PRAAx] inst2 W.readPrime zero t ≐ q)
    (h : Γ ⊢[PRAAx] W.blocks p f rank a e D X Y I G q M r u z i t) :
    Γ ⊢[PRAAx] minors p f rank a e D X Y W.kernel (bad W.kernel W.readPrime) I G q M r u z i t := by
  unfold minors
  ipra_enter [hl] with [hp,read] using [subst_prime,subst_minor,subst_inst2]
  exact minor_of_block hp read (h.allOpen.wk.impE hl)

#print axioms minors_of_forms

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
