import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussMixedDensity

/-! For genuinely symmetric integral matrices the forward product
with the frequency combination gives exactly half its polar response.
An ordinary right inverse on the initial coordinates therefore
supplies the doubled block without inverting two. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSquareShell (trace subst_trace)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Doubled

def axis (A d j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    cell (Syn.shift A) (Syn.shift j) (var 0) ≐ cell (Syn.shift A) (var 0) (Syn.shift j))

def traceAxis (T : PTm 2) (d f j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    axis (trace T (var 0) (Syn.shift x)) (Syn.shift d) (Syn.shift j))

def selfAdjoint (T : PTm 2) (d f x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ traceAxis T (Syn.shift d) (Syn.shift f) (var 0) (Syn.shift x))

ipra_subst axis [subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst traceAxis [subst_trace,subst_axis,Syn.subst_shift,Syn.shift_subst]
ipra_subst selfAdjoint [subst_traceAxis,Syn.subst_shift,Syn.shift_subst]

theorem transpose (A d q v j : PTm n) (h : Γ ⊢[PRAAx] axis A d j) :
    Γ ⊢[PRAAx] linear A q d v j ≐ backward A q d v j := by
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_rowData]
  ipra_rw [coefficient_at,transposed_at]
  have a := h.allOpen.wk.impE hi
  unfold Syn.shift at a
  ipra_rw [a] using [SpreadNeighborScalar.subst_residue]

theorem at_axis (A d j : PTm n) (h : Γ ⊢[PRAAx] axis A d j) :
    Γ ⊢[PRAAx] symmetricAt A d j := by
  unfold symmetricAt
  ipra_enter [hi] using [SpreadNeighborScalar.subst_residue,subst_cell]
  have c := h.allOpen.wk.impE hi
  unfold Syn.shift at c
  ipra_rw [c] using [SpreadNeighborScalar.subst_residue]

theorem at_trace (T : PTm 2) (d f j x : PTm n) (h : Γ ⊢[PRAAx] traceAxis T d f j x) :
    Γ ⊢[PRAAx] symmetric T d f j x := by
  unfold symmetric
  ipra_enter [hl] using [subst_symmetricAt,subst_trace]
  exact at_axis _ _ _ (h.allOpen.wk.impE hl)

theorem at_two (T : PTm 2) (d f x : PTm n) (h : Γ ⊢[PRAAx] selfAdjoint T d f x) :
    Γ ⊢[PRAAx] symmetricForms T d f x := by
  unfold symmetricForms
  ipra_enter [hj] using [subst_symmetric]
  exact at_trace _ _ _ _ _ (h.allOpen.wk.impE hj)

def forwardBody (T : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  digit (fstT a) (fstT b) (var 0) *
    linear (trace T (var 0) (sndT b)) (fstT a) (sndT a) (sndT c) (fstT c)

def forward (T : PTm 2) (q d f b v x j : PTm n) :=
  ap2 (sumF (forwardBody T)) f (bundle q d b j v x)

ipra_subst forward [subst_bundle]

theorem forward_at (T : PTm 2) (q d b j v x ℓ : PTm n) :
    Γ ⊢[PRAAx] inst2 (forwardBody T) ℓ (bundle q d b j v x) ≐
      digit q b ℓ*linear (trace T ℓ x) q d v j := by
  ipra_eval [forwardBody,bundle,subst_digit,subst_linear,subst_trace]

theorem double (T : PTm 2) (q d f b v x j : PTm n)
    (h : Γ ⊢[PRAAx] traceAxis T d f j x) :
    Γ ⊢[PRAAx] field T q d f b v x j ≐ two*forward T q d f b v x j := by
  apply sum_scale_bounded
  ipra_enter [hl] using [subst_bundle]
  ipra_rw [field_at,forward_at]
  have a := transpose _ _ (Syn.shift q) (Syn.shift v) _ (h.allOpen.wk.impE hl)
  unfold Syn.shift at a
  unfold component both
  ipra_rw [a]
  ipra_ring

#print axioms at_two

end Doubled

#print axioms Doubled.double

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
