import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedIteration

/-! # Pure block permutations

Use the identity as every local map. Then the return and commutation
tests reduce to equalities of indices. These reductions work for any
tags in range, even before proving they form a permutation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (range subst_range range_at)
open LeanProofs.IPRA.Foundations.Iteration (run_start)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct distinctFrom)
open RationalCyclicAction (translateEntry translateEntry_at)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b N d j : PTm n}

def units (m N : PTm n) := sequence (identityMat (var 1)) N m

def permute (a m N : PTm n) := sparseAction a (units m N) m N

def closes (a N d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    destination (Syn.shift a) (var 0) (Syn.shift d) ≐ var 0)

def commuteTags (a b N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift a) (entry (Syn.shift b) (var 0)) ≐
      entry (Syn.shift b) (entry (Syn.shift a) (var 0)))

ipra_subst units
ipra_subst permute [subst_sparseAction,subst_units]
ipra_subst closes [Syn.shift_subst,Syn.subst_shift,subst_destination]
ipra_subst commuteTags [Syn.shift_subst,Syn.subst_shift,subst_entry]

theorem units_at (m : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (units m N) j ≐ identityMat m := by
  refine (sequence_decode (identityMat (var 1)) (x := m) hj).eqTrans ?_
  ipra_eval [subst_identityMat]

theorem permute_tagged (m : PTm n) (ha : Γ ⊢[PRAAx] range a N) :
    Γ ⊢[PRAAx] taggedAction (permute a m N) a (units m N) m N :=
  tagged_of_sparse _ _ ha

theorem closes_at (hc : Γ ⊢[PRAAx] closes a N d) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] destination a j d ≐ j := by
  ipra_elim hc at j with [hj] using [closes,subst_destination]

theorem destination_first (a j t : PTm n) :
    Γ ⊢[PRAAx] destination a j (succ t) ≐ destination a (entry a j) t := by
  rw [← translateEntry_at]
  exact run_start translateEntry t j a

theorem distinct_of_closes {z : PTm n} (hc : Γ ⊢[PRAAx] closes a N (succ z)) :
    Γ ⊢[PRAAx] distinct a N := by
  unfold distinct distinctFrom
  ipra_enter [hi,hj,eq] with [hc] using [subst_closes,subst_entry,neg]
  ipra_scope [i,j] sh Δ shifting [a,z]
  have inv := (destination_first a' i z').eqSymm.eqTrans (closes_at hc hi)
  have inv' := (destination_first a' j z').eqSymm.eqTrans
    (closes_at hc (lt_of_lt_of_le hj (le_of_lt hi)))
  ipra_rw [eq] at inv using [subst_destination]
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) (inv.eqSymm.eqTrans inv') hj)

theorem commuteTags_at (h : Γ ⊢[PRAAx] commuteTags a b N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry a (entry b j) ≐ entry b (entry a j) := by
  ipra_elim h at j with [hj] using [commuteTags,subst_entry]

theorem accumulated_units (m d : PTm n) (ha : Γ ⊢[PRAAx] range a N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (accumulated a (units m N) j m d) (identityMat m) m m := by
  ipra_binduct d using [subst_matEq,subst_accumulated,subst_units,subst_identityMat]
  · exact matEq_of_eq (accumulated_zero _ _ _ _)
  · ipra_step [ih] with [ha,hj] using [subst_range,subst_matEq,subst_accumulated,subst_units,subst_identityMat]
    ipra_scope i sh Δ shifting [m]
    have valid := destination_lt_of_range i ha hj
    ipra_rw [accumulated_succ,units_at m' valid] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_id_left _ _ _) ih

theorem permute_returns (m : PTm n) (ha : Γ ⊢[PRAAx] range a N)
    (hc : Γ ⊢[PRAAx] closes a N d) :
    Γ ⊢[PRAAx] taggedReturns a (units m N) m N d := by
  unfold taggedReturns
  ipra_enter [hj] with [ha,hc] using [subst_range,subst_closes,subst_units,subst_destination,
    subst_accumulated,subst_matEq,subst_identityMat]
  exact .andI (closes_at hc hj) (accumulated_units _ _ ha hj)

theorem permute_square (m : PTm n) (ha : Γ ⊢[PRAAx] range a N) (hb : Γ ⊢[PRAAx] range b N)
    (h : Γ ⊢[PRAAx] commuteTags a b N) :
    Γ ⊢[PRAAx] taggedSquare a (units m N) b (units m N) m N := by
  unfold taggedSquare
  ipra_enter [hj] with [ha,hb,h] using [subst_range,subst_commuteTags,subst_entry,
    subst_units,subst_matEq,subst_matMul]
  refine .andI (commuteTags_at h hj) (matMul_congr_left _ _ _ _ (matEq_of_eq ?_))
  exact (units_at _ (range_at _ _ _ hb hj)).eqTrans (units_at _ (range_at _ _ _ ha hj)).eqSymm

#print axioms permute_tagged
#print axioms distinct_of_closes
#print axioms permute_returns
#print axioms permute_square

end LeanProofs.IPRA.Analysis.RationalBlockProjection
