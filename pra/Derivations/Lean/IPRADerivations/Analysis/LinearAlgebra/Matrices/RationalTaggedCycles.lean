import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedLabels
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicTraceBound

/-! # Cyclic action laws from local squares, returns and labels

Each generator may use its own labelling of the block columns. A label
advances by one modulo the period, so the positive powers preceding the
period have no returning block and hence zero trace. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArgmin (reflexive subst_rationalLE)
open RationalCyclicAction (commuting periodic traceBound subst_commuting subst_periodic
  subst_traceBound nonpositivePowers nonpositiveFamily subst_nonpositivePowers subst_power
  trace_bound_of_nonpositive)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalMatrixAlgebra (subst_matEq subst_identityMat)
open RationalMatrixTraceAndProjectors (subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T C a V m N f d z s : PTm n}

def returns (a V m N d f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    taggedReturns (entry (Syn.shift a) (var 0)) (entry (Syn.shift V) (var 0))
      (Syn.shift m) (Syn.shift N) (Syn.shift d))

def labels (C a N d f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    cyclicLabels (entry (Syn.shift C) (var 0)) (entry (Syn.shift a) (var 0))
      (Syn.shift N) (Syn.shift d))

ipra_subst returns [Syn.shift_subst,Syn.subst_shift,subst_taggedReturns,subst_entry]
ipra_subst labels [Syn.shift_subst,Syn.subst_shift,subst_cyclicLabels,subst_entry]

theorem periodic_of_returns (h : Γ ⊢[PRAAx] taggedFamily T a V m N f)
    (r : Γ ⊢[PRAAx] returns a V m N d f) :
    Γ ⊢[PRAAx] periodic T (N*m) d f := by
  unfold periodic
  ipra_enter [hi] using [subst_matEq,subst_power,subst_entry,subst_identityMat]
  exact tagged_power_identity (h.allOpen.wk.impE hi) (r.allOpen.wk.impE hi)

theorem nonpositive_of_labels (h : Γ ⊢[PRAAx] taggedAction A a V m N)
    (l : Γ ⊢[PRAAx] cyclicLabels C a N (succ z)) :
    Γ ⊢[PRAAx] nonpositivePowers A (N*m) z := by
  unfold nonpositivePowers
  ipra_enter [hi] with [h,l] using [subst_taggedAction,subst_cyclicLabels,subst_rationalLE,
    subst_matTrace,subst_power,subst_scalarZero]
  have moved := noReturns_of_labels (tagged_range h) l (.eqRefl _) hi
  ipra_rw [tagged_power_trace_zero h moved] using [subst_rationalLE]
  exact reflexive _

theorem trace_of_labels (h : Γ ⊢[PRAAx] taggedFamily T a V m N f)
    (l : Γ ⊢[PRAAx] labels C a N (succ z) f) :
    Γ ⊢[PRAAx] traceBound T (N*m) (succ z) f (N*m) := by
  apply trace_bound_of_nonpositive
  unfold nonpositiveFamily
  ipra_enter [hi] using [subst_nonpositivePowers,subst_entry]
  exact nonpositive_of_labels (h.allOpen.wk.impE hi) (l.allOpen.wk.impE hi)

theorem cyclic_laws (dim : Γ ⊢[PRAAx] s ≐ N*m)
    (h : Γ ⊢[PRAAx] taggedFamily T a V m N f)
    (q : Γ ⊢[PRAAx] squares a V m N f)
    (r : Γ ⊢[PRAAx] returns a V m N (succ z) f)
    (l : Γ ⊢[PRAAx] labels C a N (succ z) f) :
    Γ ⊢[PRAAx] commuting T s f ⋏ periodic T s (succ z) f ⋏ traceBound T s (succ z) f s := by
  ipra_rw [dim] using [subst_commuting,subst_periodic,subst_traceBound]
  exact .andI (commuting_of_squares h q) (.andI (periodic_of_returns h r) (trace_of_labels h l))

#print axioms periodic_of_returns
#print axioms trace_of_labels
#print axioms cyclic_laws

end LeanProofs.IPRA.Analysis.RationalBlockProjection
