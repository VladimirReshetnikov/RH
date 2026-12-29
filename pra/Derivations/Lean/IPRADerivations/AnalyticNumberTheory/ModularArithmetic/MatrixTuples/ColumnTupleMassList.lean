import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMassRecord

/-! # Lifting a list of scalar records to residue records

Use one fixed program for the regular action. The list parameter
carries the modulus and matrix order alongside the original data,
so each entry can select its own refinement level. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PrimaryFamily (residueList residueValid subst_residueValid)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F c H : PTm 2} {p m N x i : PTm n}

def massList (F c H : PTm 2) (p m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    massValid F c (Syn.shift p) (Syn.shift m) (inst2 H (var 0) (Syn.shift x)))

def massArgs (p m x : PTm n) := pairT (pairT p m) x

def massEntries (c H : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  massLift c (fstT u) (sndT u) (inst2 H (var 0) (sndT (var 1)))

ipra_subst massList [Syn.shift_subst,Syn.subst_shift,subst_massValid,subst_inst2]
ipra_subst massArgs

theorem massList_at (h : Γ ⊢[PRAAx] massList F c H p m N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] massValid F c p m (inst2 H i x) := by
  ipra_elim h at i with [hi] using [massList,subst_massValid,subst_inst2]

theorem massEntries_at (c H : PTm 2) (p m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (massEntries c H) i (massArgs p m x) ≐ massLift c p m (inst2 H i x) := by
  ipra_eval! [massEntries,massArgs,subst_massLift,subst_inst2]

theorem massList_residueList (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] massList F c H p m N x) :
    Γ ⊢[PRAAx] residueList F residueProgram (massEntries c H) p m N (massArgs p m x) := by
  unfold residueList
  ipra_enter [hi] with [hp,hm,h] using [Fermat.subst_prime,subst_massList,subst_residueValid,subst_inst2,subst_massArgs]
  ipra_rw [massEntries_at] using [subst_residueValid]
  exact massLift_valid hp hm (massList_at h hi)

#print axioms massList_at
#print axioms massEntries_at
#print axioms massList_residueList

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
