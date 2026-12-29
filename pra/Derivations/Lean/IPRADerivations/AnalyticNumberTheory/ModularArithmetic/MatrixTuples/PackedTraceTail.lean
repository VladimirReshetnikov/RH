import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitPartition
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalTailMask

/-! # A trace cutoff induced by the scaled lattice tests

On the prescribed prefix all matrices are units and the table retains
every term. Later matrices need only have well-formed entries. Even if
they share a signature with the prefix, they occur at most once. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (tailMask)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (wellFormedRect subst_wellFormedRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L N x : PTm n}

def tailData (p a m L x : PTm n) := pairT (pairT p a) (pairT m (pairT L x))

def traceMask (F G B : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  let x := sndT (sndT v)
  splitCount F G B (fstT u) (sndT u) (fstT v) (fstT (sndT v)) x (inst2 G (var 0) x)

def expansionRows (G : PTm 2) (p m L N x : PTm n) :=
  let K := inst2 G (var 0) (Syn.shift x)
  let d := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (lt (var 0) (Syn.shift L) ⟶ frameTest (Syn.shift p) d d
      (localPack (Syn.shift p) one d d K) ≐ one) ⋏
    (le (Syn.shift L) (var 0) ⟶ wellFormedRect K d d))

ipra_subst tailData [subst_pairT]
ipra_subst expansionRows [Syn.shift_subst,Syn.subst_shift,subst_frameTest,subst_localPack,
  subst_inst2,subst_wellFormedRect]

theorem traceMask_at (F G B : PTm 2) (p a m L x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceMask F G B) i (tailData p a m L x) ≐
      splitCount F G B p a m L x (inst2 G i x) := by
  ipra_eval! [traceMask,tailData,subst_splitCount,subst_inst2]

theorem traceMask_tail (hp : Γ ⊢[PRAAx] prime p)
    (cover : Γ ⊢[PRAAx] splitCoverage F G B p a m L x)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (rows : Γ ⊢[PRAAx] expansionRows G p m L N x) :
    Γ ⊢[PRAAx] tailMask (traceMask F G B) L N (tailData p a m L x) := by
  unfold tailMask
  ipra_enter [hi] with [hp,cover,tab] using [Fermat.subst_prime,subst_splitCoverage,
    subst_splitIntegrals,subst_inst2,subst_tailData]
  ipra_scope i _ _ shifting [L]
  have row := rows.allOpen.wk.impE hi
  ipra_rw [traceMask_at] using [subst_splitCount]
  ipra_cases (lt_or_le i L') as [early,late] with [hp,cover,tab,row]
  · exact .orI₁ (splitCovered.count hp tab (row.andE₁.impE early) (splitCoverage.atIndex cover early))
  exact .orE (splitCount_bit hp tab (row.andE₂.impE late))
    (.orI₂ (.andI late.wk .hyp0)) (.orI₁ .hyp0)

#print axioms traceMask_at
#print axioms traceMask_tail

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
