import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicRank

/-! # Bounding the trace of a cyclic orbit sum

The zeroth power contributes the dimension. If every subsequent
power in the sum has nonpositive trace, the same upper bound holds
for the sum. The estimate does not require periodicity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_congr add_monotone)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr matTrace_add
  matTrace_zero matTrace_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T s z f i : PTm n}

/-- All powers of exponents 1 through `z` have nonpositive trace. -/
def nonpositivePowers (A s z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift z) ⟶ rationalLE
    (matTrace (power (Syn.shift A) (Syn.shift s) (succ (var 0))) (Syn.shift s)) scalarZero)

def nonpositiveFamily (T s z f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    nonpositivePowers (entry (Syn.shift T) (var 0)) (Syn.shift s) (Syn.shift z))

ipra_subst nonpositivePowers [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,
  subst_matTrace,subst_power,subst_scalarZero]
ipra_subst nonpositiveFamily [Syn.shift_subst,Syn.subst_shift,subst_nonpositivePowers,subst_entry]

theorem nonpositive_at (h : Γ ⊢[PRAAx] nonpositivePowers A s z) (hi : Γ ⊢[PRAAx] lt i z) :
    Γ ⊢[PRAAx] rationalLE (matTrace (power A s (succ i)) s) scalarZero := by
  ipra_elim h at i with [hi] using
    [nonpositivePowers,subst_rationalLE,subst_matTrace,subst_power,subst_scalarZero]

theorem orbit_trace_succ (A s i : PTm n) :
    Γ ⊢[PRAAx] matTrace (orbitSum A s (succ i)) s ≐
      add (matTrace (orbitSum A s i) s) (matTrace (power A s i) s) :=
  (matTrace_congr (orbit_succ A s i) (.eqRefl _)).eqTrans (matTrace_add _ _ _)

theorem orbit_trace_one (A s : PTm n) :
    Γ ⊢[PRAAx] matTrace (orbitSum A s one) s ≐ natCode s := by
  have base := (matTrace_congr (Γ := Γ) (orbit_zero A s) (.eqRefl _)).eqTrans (matTrace_zero s)
  have id := (matTrace_congr (Γ := Γ) (power_zero A s) (.eqRefl _)).eqTrans (matTrace_id s)
  exact (orbit_trace_succ A s zero).eqTrans ((add_congr base id).eqTrans
    ((natCode_add zero s).eqTrans (natCode_congr (zero_add s))))

theorem orbit_trace_bound (h : Γ ⊢[PRAAx] nonpositivePowers A s z) :
    Γ ⊢[PRAAx] rationalLE (matTrace (orbitSum A s (succ z)) s) (natCode s) := by
  ipra_induct_upto z (le_QF _ _) using [subst_rationalLE,subst_matTrace,subst_orbitSum,subst_natCode]
  · exact rationalLE_congr (orbit_trace_one A s).eqSymm (.eqRefl _) (reflexive _)
  · ipra_step [ih,hi] using [subst_rationalLE,subst_matTrace,subst_orbitSum,subst_natCode]
    exact rationalLE_congr (orbit_trace_succ _ _ _).eqSymm
      ((natCode_add _ zero).eqTrans (natCode_congr (add_zero _)))
      (add_monotone _ _ _ _ ih (h.allOpen.wk2.impE hi))

theorem trace_bound_of_nonpositive (h : Γ ⊢[PRAAx] nonpositiveFamily T s z f) :
    Γ ⊢[PRAAx] traceBound T s (succ z) f s := by
  ipra_enter [hi]
  exact orbit_trace_bound (h.allOpen.wk.impE hi)

#print axioms orbit_trace_bound
#print axioms trace_bound_of_nonpositive

end LeanProofs.IPRA.Analysis.RationalCyclicAction
