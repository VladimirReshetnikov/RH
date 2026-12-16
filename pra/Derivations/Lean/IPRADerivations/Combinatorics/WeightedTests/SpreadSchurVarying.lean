import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurCancellation
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurSlices

/-! # Transferring a directional estimate to one column of a mixture

Each row uses its own frame divisor. Clear it before summing, then
cancel the common positive denominator of the direction. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur.Direction

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A : PTm 2} {N f w y B M b j k X d U I : PTm n}

def up (s : Direction n) : Direction (n+1) :=
  ⟨s.tag,s.addr,s.frame,s.cutoff,s.kernel,Syn.shift s.z,Syn.shift s.a,
    Syn.shift s.h,Syn.shift s.v,Syn.shift s.m,Syn.shift s.q⟩

def column (s : Direction n) (A : PTm 2) (N f w y B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (s.up.divisor (var 0) (Syn.shift N)*inst2 A (Syn.shift w) (pairT (var 0) (Syn.shift y)))
      (s.up.value (var 0) (Syn.shift f)*Syn.shift B))

private theorem weighted_sum {F G : PTm 2} {x c : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift c*inst2 F (var 0) (Syn.shift x)) (inst2 G (var 0) (Syn.shift y)*Syn.shift B))) :
    Γ ⊢[PRAAx] le (c*ap2 (sumF F) N x) (ap2 (sumF G) N y*B) := by
  ipra_sum_lin on N [hi]
  exact h.allOpen.wk.impE hi

theorem column_term (s : Direction n) {i a : PTm n} (hi : Γ ⊢[PRAAx] lt i N)
    (price : Γ ⊢[PRAAx] le (s.divisor i N*a) (s.value i f*B)) :
    Γ ⊢[PRAAx] le (s.den N*a) (inst2 s.body i (s.args N f)*B) := by
  apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (s.divisor i N) from one_le_positive _)
  refine le_congr (by ipra_ring) ?_ (mul_le_mul_left (s.den N) price)
  exact ((mul_assoc _ _ _).eqSymm.eqTrans
    (congrMul (s.exact_value f hi).eqSymm (.eqRefl _))).eqTrans (mul_assoc _ _ _)

theorem column_sum (s : Direction n) (h : Γ ⊢[PRAAx] s.column A N f w y B) :
    Γ ⊢[PRAAx] le (s.den N*ap2 (sumF (colB (nodes A))) N (pairT w y)) (s.total N f*B) := by
  unfold total den args
  apply weighted_sum
  ipra_enter [hi] using [subst_shareDen,subst_shareData,subst_inst2]
  ipra_rw [node_col]
  exact s.up.column_term hi (h.allOpen.wk.impE hi)

theorem varying (s : Direction n) (h : Γ ⊢[PRAAx] s.column A N f w y B)
    (bound : Γ ⊢[PRAAx] massBound M b j k f X d (s.den N*U) I (s.total N f)) :
    Γ ⊢[PRAAx] massBound M b j k f X d (B*U) I (ap2 (sumF (colB (nodes A))) N (pairT w y)) := by
  unfold massBound at *
  apply Common.mul_cancel_le (s.den_pos N)
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left (pw M (two*j*(k*f))*pw X (quo k two)) (s.column_sum h))) ?_
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right B bound)

#print axioms column_sum
#print axioms varying

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur.Direction
