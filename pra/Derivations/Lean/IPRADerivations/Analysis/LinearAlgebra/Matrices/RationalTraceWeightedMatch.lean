import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters

/-! # Evaluating a weighted trace against a fixed operator

Each term of a scalar sum need only match its weighted trace as a
rational value. Canonical addition gives equality of the resulting
codes, including for an empty family. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 18200

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (add_rationalEq_congr rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianRealPart (rational_sum_zero)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open private empty_trace trace_step from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters

variable {n : ℕ} {Γ : List (Fm PTm n)} {c V H : PTm 2} {N w u O s x k : PTm n}

def weightedTraceMatch (c V H : PTm 2) (N w u O s x : PTm n) :=
  let m := Syn.shift s
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (multiply (inst2 c (var 0) (Syn.shift w))
      (matTrace (matMul (inst2 V (var 0) (Syn.shift u)) (Syn.shift O) m m m) m))
      (inst2 H (var 0) (Syn.shift x)))

ipra_subst weightedTraceMatch [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,
  subst_multiply,subst_matTrace,subst_matMul,subst_inst2]

theorem weightedTraceMatch_at (h : Γ ⊢[PRAAx] weightedTraceMatch c V H N w u O s x)
    (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] rationalEq (multiply (inst2 c k w) (matTrace (matMul (inst2 V k u) O s s s) s))
      (inst2 H k x) := by
  ipra_elim h at k with [hk] using [weightedTraceMatch,subst_rationalEq,
    subst_multiply,subst_matTrace,subst_matMul,subst_inst2]

theorem weighted_trace_of_match (h : Γ ⊢[PRAAx] weightedTraceMatch c V H N w u O s x) :
    Γ ⊢[PRAAx] matTrace (matMul (weighted c V N w u s) O s s s) s ≐ sum H N x := by
  ipra_induct_upto N using [subst_matTrace,subst_matMul,subst_weighted,subst_sum]
  · exact (empty_trace c V O w u s).eqTrans (rational_sum_zero H x).eqSymm
  · ipra_step [ih,hk] with [h] using [subst_matTrace,subst_matMul,subst_weighted,
      subst_sum,subst_weightedTraceMatch]
    exact ipra_chain [trace_step c V _ _ _ _ _,
      add_rationalEq_congr (rationalEq_of_eq ih) (weightedTraceMatch_at h hk),← RationalFiniteSum.sum_succ H _ _]

#print axioms weightedTraceMatch_at
#print axioms weighted_trace_of_match

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
