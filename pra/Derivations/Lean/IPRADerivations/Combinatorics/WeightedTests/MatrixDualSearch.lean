import IPRADerivations.Combinatorics.WeightedTests.MatrixDualBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitAdjointPairing
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentProduct

/-! # Compute the dual action from one table of packed matrices

The modulus and dimension are in the slot payload. Search the
original action for a preimage of each coordinate vector. Every
injective table supplies the adjoint identities needed for the
pairing, including over composite moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Analysis.FiniteInjectionInverse (injective preimage preimage_spec subst_injective)
open private subst_preimage from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse
open ResiduePivot (packedMap packed_at packed_range basisPreimages dual_right subst_matVec)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R : PTm 2} {q d z g j i G f : PTm n}

def dualRows (R : PTm 2) : PTm 2 :=
  let a := var 1
  let w := sndT (sndT a)
  let q := fstT w
  let d := fstT (sndT w)
  preimage (packedMap R) (pw q d) (space q d a) (pw q (var 0))

theorem dualRows_at (R : PTm 2) (q d z g j i : PTm n) :
    let a := atRow g j (space q d z)
    Γ ⊢[PRAAx] inst2 (dualRows R) i a ≐ preimage (packedMap R) (pw q d) (space q d a) (pw q i) := by
  intro a
  unfold a
  ipra_eval [dualRows,atRow,space,subst_preimage,pw]

def unitAt (R : PTm 2) (q d z g j : PTm n) :=
  injective (packedMap R) (pw q d) (space q d (atRow g j z))

def units (R : PTm 2) (G q d f z : PTm n) :=
  let s := fun v : PTm n => Syn.shift (Syn.shift v)
  Fm.all (lt (var 0) (Syn.shift G) ⟶ Fm.all (lt (var 0) (s f) ⟶
    unitAt R (s q) (s d) (s z) (var 1) (var 0)))

ipra_subst unitAt [subst_injective,subst_space,subst_atRow,pw]
ipra_subst units [Syn.shift_subst,Syn.subst_shift,subst_unitAt]

theorem solve_at (hq : Γ ⊢[PRAAx] le two q)
    (unit : Γ ⊢[PRAAx] unitAt R q d (space q d z) g j) (hi : Γ ⊢[PRAAx] lt i d) :
    let a := atRow g j (space q d z)
    Γ ⊢[PRAAx] ResiduePivot.matVec R q d (inst2 (dualRows R) i a) a ≐ pw q i := by
  intro a
  have range := packed_range R d a (le_trans Common.one_le_two hq)
  have sol := preimage_spec _ _ _ _ range unit (ResiduePivot.basis_lt hq hi)
  unfold a
  ipra_rw [dualRows_at R q d z g j i] using [subst_matVec]
  exact (packed_at R q d _ _).eqSymm.eqTrans sol.andE₂

theorem basis_solutions (hq : Γ ⊢[PRAAx] le two q)
    (unit : Γ ⊢[PRAAx] unitAt R q d (space q d z) g j) :
    Γ ⊢[PRAAx] basisPreimages R (dualRows R) q d (atRow g j (space q d z)) := by
  unfold basisPreimages
  ipra_enter [hi] with [hq,unit] using [subst_unitAt,subst_space,subst_atRow,subst_matVec,subst_inst2,pw]
  exact solve_at hq unit hi

theorem computed_adjoint (hq : Γ ⊢[PRAAx] le two q)
    (allUnits : Γ ⊢[PRAAx] units R G q d f (space q d z)) :
    Γ ⊢[PRAAx] adjointOn R (dualRows R) G q d f (space q d z) := by
  have rows := allUnits.allOpen
  unfold adjointOn adjointRow adjointAt
  ipra_enter [hg] with [hq] using [subst_space,subst_atRow,subst_matVec,subst_valAt,pw]
  have places := (rows.wk.impE hg).allOpen
  ipra_enter [hj] with [hq] using [subst_space,subst_atRow,subst_matVec,subst_valAt,pw]
  simp only [Syn.shift,List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.subst_var,subst_space] at places
  have unit := places.wk.impE hj
  ipra_enter [hv] with [hq,unit] using [subst_unitAt,subst_space,subst_atRow,subst_matVec,subst_valAt,pw]
  exact dual_right hq (basis_solutions hq unit) hv

#print axioms basis_solutions
#print axioms computed_adjoint

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
