import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedPower
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaugeTranslations
import IPRADerivations.Foundations.Iteration

/-! # Iterating a tagged block action

Starting in a given block, repeatedly read the next tag and multiply
the corresponding local matrices. These two computations determine the
block column of every power. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode entry_congr)
open LeanProofs.IPRA.Foundations.TraceInvariant (run run_zero run_succ)
open LeanProofs.IPRA.Foundations.Iteration (orbit orbit_at subst_run)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (range subst_range range_at)
open RationalBlockRank (selector subst_selector)
open RationalCyclicAction (power subst_power translateEntry translateEntry_at)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A a U m N i k j : PTm n}

def destination (a j i : PTm n) := run translateEntry i j a

ipra_subst destination [subst_run]

theorem destination_zero (a j : PTm n) : Γ ⊢[PRAAx] destination a j zero ≐ j :=
  run_zero translateEntry j a

theorem destination_succ (a j i : PTm n) :
    Γ ⊢[PRAAx] destination a j (succ i) ≐ entry a (destination a j i) := by
  rw [← translateEntry_at]
  exact run_succ translateEntry i j a

theorem tagged_range (h : Γ ⊢[PRAAx] taggedAction A a U m N) :
    Γ ⊢[PRAAx] range a N := by
  unfold range
  ipra_enter [hj] with [h] using [subst_taggedAction,subst_entry]
  exact (taggedAction_at h hj).andE₁

theorem destination_lt_of_range (i : PTm n) (h : Γ ⊢[PRAAx] range a N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (destination a j i) N := by
  ipra_induct i using [subst_destination]
  · exact lt_congr (destination_zero _ _).eqSymm (.eqRefl _) hj
  · ipra_step [ih] with [h] using [subst_range,subst_destination]
    exact lt_congr (destination_succ _ _ _).eqSymm (.eqRefl _) (range_at _ _ _ h ih)

theorem destination_lt (i : PTm n) (h : Γ ⊢[PRAAx] taggedAction A a U m N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (destination a j i) N :=
  destination_lt_of_range i (tagged_range h) hj

def positions (a j i : PTm n) := sequence (orbit translateEntry) (succ i) (pairT j a)

private def factorBody : PTm 2 :=
  let x := sndT (var 1)
  entry (sndT x) (destination (fstT x) (fstT (var 1)) (var 0))

def factors (a U j i : PTm n) := sequence factorBody i (pairT j (pairT a U))

def accumulated (a U j m i : PTm n) := pathProduct (factors a U j i) m i

ipra_subst positions
ipra_subst factors
ipra_subst accumulated [subst_pathProduct,subst_factors]

theorem positions_at (a j : PTm n) (hk : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] entry (positions a j i) k ≐ destination a j k :=
  (sequence_decode (orbit translateEntry) (x := pairT j a) (Order.lt_succ_of_le hk)).eqTrans
    (orbit_at _ _ _ _)

theorem factors_at (a U j : PTm n) (hk : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] entry (factors a U j i) k ≐ entry U (destination a j k) := by
  refine (sequence_decode factorBody (x := pairT j (pairT a U)) hk).eqTrans ?_
  ipra_eval [factorBody,subst_entry,subst_destination]

private theorem prefix_product (a U j m : PTm n) (hk : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] pathProduct (factors a U j (succ i)) m k ≐ pathProduct (factors a U j i) m k := by
  ipra_induct_upto k using [subst_pathProduct,subst_factors]
  · exact (pathProduct_zero _ _).eqTrans (pathProduct_zero _ _).eqSymm
  · ipra_step [ih,ht] with [hk] using [subst_pathProduct,subst_factors]
    ipra_scope t sh Δ shifting [a,U,j,i]
    have h := lt_of_lt_of_le ht hk
    ipra_rw [pathProduct_succ,pathProduct_succ,ih,
      factors_at a' U' j' (Order.lt_succ_of_le (le_of_lt h)),factors_at a' U' j' h] using [subst_matMul]

theorem accumulated_zero (a U j m : PTm n) :
    Γ ⊢[PRAAx] accumulated a U j m zero ≐ identityMat m :=
  pathProduct_zero _ _

theorem accumulated_succ (a U j m i : PTm n) :
    Γ ⊢[PRAAx] accumulated a U j m (succ i) ≐
      matMul (entry U (destination a j i)) (accumulated a U j m i) m m m := by
  unfold accumulated
  ipra_rw [pathProduct_succ,factors_at a U j (le_refl (succ i)),
    prefix_product a U j m (le_refl i)] using [subst_matMul]

theorem tagged_path (i : PTm n) (h : Γ ⊢[PRAAx] taggedAction A a U m N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] columnPath A (positions a j i) (factors a U j i) m N i := by
  unfold columnPath
  ipra_enter [hk] with [h,hj] using [subst_taggedAction,subst_positions,subst_factors,subst_entry,
    subst_matEq,subst_matMul,subst_selector]
  ipra_scope k sh Δ shifting [a,U,j]
  ipra_rw [positions_at a' j' (le_of_lt hk),positions_at a' j' hk,
    factors_at a' U' j' hk,destination_succ] using [subst_matEq,subst_matMul,subst_selector]
  exact (taggedAction_at h (destination_lt k h hj)).andE₂

theorem tagged_power_column (i : PTm n) (h : Γ ⊢[PRAAx] taggedAction A a U m N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (power A (N*m) i) (selector N m j) (N*m) (N*m) m)
      (matMul (selector N m (destination a j i)) (accumulated a U j m i) (N*m) m m) (N*m) m := by
  have col := power_column (tagged_path i h hj)
  ipra_rw [positions_at a j (zero_le i),destination_zero,positions_at a j (le_refl i)] at col
    using [subst_matEq,subst_matMul,subst_selector]
  exact col

def taggedReturns (a U m N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    destination (Syn.shift a) (var 0) (Syn.shift i) ≐ var 0 ⋏
      matEq (accumulated (Syn.shift a) (Syn.shift U) (var 0) (Syn.shift m) (Syn.shift i))
        (identityMat (Syn.shift m)) (Syn.shift m) (Syn.shift m))

def noReturns (a N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ destination (Syn.shift a) (var 0) (Syn.shift i)))

ipra_subst taggedReturns [Syn.shift_subst,Syn.subst_shift,subst_destination,subst_accumulated,
  subst_matEq,subst_identityMat]
ipra_subst noReturns [Syn.shift_subst,Syn.subst_shift,subst_destination,neg]

theorem taggedReturns_at (h : Γ ⊢[PRAAx] taggedReturns a U m N i) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] destination a j i ≐ j ⋏ matEq (accumulated a U j m i) (identityMat m) m m := by
  ipra_elim h at j with [hj] using [taggedReturns,subst_destination,subst_accumulated,
    subst_matEq,subst_identityMat]

theorem noReturns_at (h : Γ ⊢[PRAAx] noReturns a N i) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] neg (j ≐ destination a j i) := by
  ipra_elim h at j with [hj] using [noReturns,subst_destination,neg]

private def routeBody : PTm 2 := positions (fstT (var 1)) (var 0) (sndT (var 1))
private def listBody : PTm 2 :=
  factors (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

def routes (a N i : PTm n) := sequence routeBody N (pairT a i)
def blockLists (a U N i : PTm n) := sequence listBody N (pairT a (pairT U i))

ipra_subst routes
ipra_subst blockLists

theorem routes_at (a i : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (routes a N i) j ≐ positions a j i := by
  refine (sequence_decode routeBody (x := pairT a i) hj).eqTrans ?_
  ipra_eval [routeBody,subst_positions]

theorem blockLists_at (a U i : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (blockLists a U N i) j ≐ factors a U j i := by
  refine (sequence_decode listBody (x := pairT a (pairT U i)) hj).eqTrans ?_
  ipra_eval [listBody,subst_factors]

theorem route_spec (i : PTm n) (h : Γ ⊢[PRAAx] taggedAction A a U m N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let J := entry (routes a N i) j
    let B := entry (blockLists a U N i) j
    Γ ⊢[PRAAx] columnPath A J B m N i ⋏ entry J zero ≐ j ⋏ entry J i ≐ destination a j i := by
  dsimp only
  have e := routes_at a i hj
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_rw [e,blockLists_at a U i hj] using [subst_columnPath]
    exact tagged_path i h hj
  · exact (entry_congr e (.eqRefl _)).eqTrans
      ((positions_at a j (zero_le i)).eqTrans (destination_zero _ _))
  · exact (entry_congr e (.eqRefl _)).eqTrans (positions_at a j (le_refl i))

theorem tagged_closed (h : Γ ⊢[PRAAx] taggedAction A a U m N)
    (ret : Γ ⊢[PRAAx] taggedReturns a U m N i) :
    Γ ⊢[PRAAx] closedPaths A (routes a N i) (blockLists a U N i) m N i := by
  unfold closedPaths
  ipra_enter [hj] with [h,ret] using [subst_taggedAction,subst_taggedReturns,subst_routes,
    subst_blockLists,subst_entry,subst_columnPath,subst_pathProduct,subst_matEq,subst_identityMat]
  ipra_scope j sh Δ shifting [a,U,i]
  have route := route_spec i' h hj
  have e := taggedReturns_at ret hj
  refine .andI route.andE₁ (.andI route.andE₂.andE₁
    (.andI (route.andE₂.andE₂.eqTrans e.andE₁) ?_))
  ipra_rw [blockLists_at a' U' i' hj] using [subst_pathProduct,subst_matEq]
  exact e.andE₂

theorem tagged_moved (h : Γ ⊢[PRAAx] taggedAction A a U m N)
    (moved : Γ ⊢[PRAAx] noReturns a N i) :
    Γ ⊢[PRAAx] movedPaths A (routes a N i) (blockLists a U N i) m N i := by
  unfold movedPaths
  ipra_enter [hj] with [h,moved] using [subst_taggedAction,subst_noReturns,subst_routes,
    subst_blockLists,subst_entry,subst_columnPath,neg]
  ipra_scope j sh Δ shifting [a,U,i]
  have route := route_spec i' h hj
  refine .andI route.andE₁ (.andI route.andE₂.andE₁ (.andI ?_ ?_))
  · exact lt_congr route.andE₂.andE₂.eqSymm (.eqRefl _) (destination_lt i' h hj)
  · exact .impI ((noReturns_at moved hj).wk.impE (Prf.hyp0.eqTrans route.andE₂.andE₂.wk))

theorem tagged_power_identity (h : Γ ⊢[PRAAx] taggedAction A a U m N)
    (ret : Γ ⊢[PRAAx] taggedReturns a U m N i) :
    Γ ⊢[PRAAx] matEq (power A (N*m) i) (identityMat (N*m)) (N*m) (N*m) :=
  power_identity (tagged_closed h ret)

theorem tagged_power_trace_zero (h : Γ ⊢[PRAAx] taggedAction A a U m N)
    (moved : Γ ⊢[PRAAx] noReturns a N i) :
    Γ ⊢[PRAAx] matTrace (power A (N*m) i) (N*m) ≐ scalarZero :=
  power_trace_zero (tagged_moved h moved)

#print axioms accumulated_succ
#print axioms tagged_power_column
#print axioms tagged_power_identity
#print axioms tagged_power_trace_zero

end LeanProofs.IPRA.Analysis.RationalBlockProjection
