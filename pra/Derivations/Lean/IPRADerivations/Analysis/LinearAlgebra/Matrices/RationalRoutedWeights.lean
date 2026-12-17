import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOmittedWeights
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixWeightBalance
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization

/-! # Assign each scalar weight to a new row

The assignment can vary across samples. If the new row passes the
test, every weight assigned to it must be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)
open GaussianRationalFubini (row_entry)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (select_one)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalFiberSum (sendTo send_at send_miss)
open RationalFiniteSum (sum sum_ext termwiseEq term)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal_one condVal_zero)
open RationalSymmetricFactorization (sum_zero_of_all_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag W count A B : PTm 2} {N K z i j x : PTm n}

def route (tag count W : PTm 2) : PTm 2 :=
  inst2 (RationalFiberSum.grouped tag W) (var 0)
    (pairT (inst2 count (fstT (var 1)) (sndT (var 1))) (var 1))

theorem route_at (tag W : PTm 2) (j : PTm n) (size : Γ ⊢[PRAAx] inst2 count i z ≐ N) :
    Γ ⊢[PRAAx] weightAt (route tag count W) j i z ≐
      inst2 (RationalFiberSum.grouped tag W) j (pairT N (pairT i z)) := by
  unfold weightAt
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i z] (route tag count W) ≐ _
  simp only [route,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair _ _,snd_pair _ _,size] using [subst_inst2]

def zeroFiber (tag W : PTm 2) (N j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 tag (var 0) (Syn.shift x) ≐ Syn.shift j ⟶
    inst2 W (var 0) (Syn.shift x) ≐ scalarZero)

ipra_subst zeroFiber [Syn.subst_shift,Syn.shift_subst,subst_scalarZero]

theorem routed_zero (h : Γ ⊢[PRAAx] zeroFiber tag W N j x) :
    Γ ⊢[PRAAx] rationalEq (inst2 (RationalFiberSum.grouped tag W) j (pairT N x)) scalarZero := by
  refine rationalEq_trans (rationalEq_of_eq (RationalFiberSum.grouped_at _ _ _ _ _)) ?_
  apply sum_zero_of_all_zero
  ipra_enter [hi] using [subst_rationalEq,RationalFiniteSum.subst_term,subst_scalarZero]
  apply rationalEq_of_eq
  refine (row_entry _ _ _ _).eqTrans ?_
  have off := h.allOpen.wk.impE hi
  ipra_rcases eq_or_ne (Syn.shift j) (inst2 tag (var 0) (Syn.shift x)) as hit | miss with [off]
  · rw [send_at]
    exact (select_one _ _ _ (eqb_of_eq hit.eqSymm)).eqTrans (off.impE hit.eqSymm)
  exact send_miss W miss

def respects (tag W A B : PTm 2) (N K z x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ inst2 A (var 0) (Syn.shift z) ≐ inst2 B (var 0) (Syn.shift z) ⟶
    zeroFiber tag W (Syn.shift N) (var 0) (Syn.shift x))

ipra_subst respects [Syn.subst_shift,Syn.shift_subst,subst_zeroFiber]

theorem routed_sum (size : Γ ⊢[PRAAx] inst2 count i z ≐ N)
    (bound : Γ ⊢[PRAAx] covers tag N K (pairT i z))
    (safe : Γ ⊢[PRAAx] respects tag W A B N K z (pairT i z)) :
    Γ ⊢[PRAAx] sum (omitWeights A B (route tag count W)) K (pairT i z) ≐ sum W N (pairT i z) := by
  refine Prf.eqTrans ?_ (RationalFiberSum.total W bound)
  apply sum_ext
  unfold termwiseEq term
  ipra_enter [hj] with [size] using [subst_inst2,subst_rationalEq]
  have off := safe.allOpen.wk.impE hj
  simp only [Syn.shift,subst_pairT] at off
  refine rationalEq_trans (rationalEq_of_eq (omitted_weight _ _ _ _ _ _)) ?_
  ipra_rcases eq_or_ne (inst2 A (var 0) (Syn.shift z)) (inst2 B (var 0) (Syn.shift z))
    as hit | miss with [size,off]
  · exact rationalEq_trans (rationalEq_of_eq (condVal_one (eqb_of_eq hit)))
      (rationalEq_symm (routed_zero (off.impE hit)))
  exact rationalEq_of_eq ((condVal_zero (eqb_of_ne miss)).eqTrans (route_at tag W _ size))

def routable (tag count W A B : PTm 2) (N K J z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let x := pairT (var 0) (Syn.shift z)
    inst2 count (var 0) (Syn.shift z) ≐ Syn.shift N ⋏
    covers tag (Syn.shift N) (Syn.shift K) x ⋏
    respects tag W A B (Syn.shift N) (Syn.shift K) (Syn.shift z) x)

ipra_subst routable [Syn.subst_shift,Syn.shift_subst,subst_covers,subst_respects]

theorem routed_balance {J : PTm n} (h : Γ ⊢[PRAAx] routable tag count W A B N K J z) :
    Γ ⊢[PRAAx] weightBalance W (omitWeights A B (route tag count W)) N K J z z := by
  refine .allI (.impI ?_)
  have cert := h.allOpen.wk.impE Prf.hyp0
  exact rationalEq_of_eq (routed_sum cert.andE₁ cert.andE₂.andE₁ cert.andE₂.andE₂).eqSymm

#print axioms routed_balance
#print axioms routed_zero
#print axioms routed_sum

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
