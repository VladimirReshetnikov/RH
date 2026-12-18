import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselMiddleProduct

/-! # Pointwise stabilizers inside the Bessel sample

At each split place use coordinates in which the two fixed flags
are the first r+1 columns and the dual rows r and [r+1+k, d).
Their common stabilizer is retained by the Bessel mask. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (cell subst_cell entry_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f i j l A : PTm n}

def axis (r k i j : PTm n) :=
  le j r ⋎ (i ≐ r) ⋎ le (rightStart r k) i

def axisRow (q r k A l i : PTm n) :=
  let R := Syn.shift r
  let K := Syn.shift k
  Fm.all (lt (var 0) (dimension R K) ⟶ axis R K (Syn.shift i) (var 0) ⟶
    cell (Syn.shift q) (dimension R K) (Syn.shift A) (Syn.shift l) (Syn.shift i) (var 0) ≐
      eqb (Syn.shift i) (var 0))

def axisPlace (q r k A l : PTm n) :=
  Fm.all (lt (var 0) (dimension (Syn.shift r) (Syn.shift k)) ⟶
    axisRow (Syn.shift q) (Syn.shift r) (Syn.shift k) (Syn.shift A) (Syn.shift l) (var 0))

def fixedAxes (q r k f A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    axisPlace (Syn.shift q) (Syn.shift r) (Syn.shift k) (Syn.shift A) (var 0))

ipra_subst axis [subst_rightStart]
ipra_subst axisRow [Syn.shift_subst,Syn.subst_shift,subst_dimension,subst_axis,subst_cell,subst_eqb]
ipra_subst axisPlace [Syn.shift_subst,Syn.subst_shift,subst_dimension,subst_axisRow]
ipra_subst fixedAxes [Syn.shift_subst,Syn.subst_shift,subst_axisPlace]

theorem axis_or_free (i : PTm n) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] axis r k i j ⋎ (locked r k i j ≐ zero) := by
  ipra_cases lt_or_le r j as [late,early] with [hj]
  · ipra_cases lt_or_le i r as [early,after] with [late,hj]
    · exact .orI₂ (step_free hj (.orI₁ (.andI (lt_of_lt_of_le early (le_of_lt late)) early)))
    ipra_cases lt_or_eq_of_le after as [mid,eq] with [late,hj]
    · ipra_cases lt_or_le i (rightStart r k) as [left,right] with [late,hj,mid]
      · ipra_cases lt_or_le j (rightStart r k) as [inside,out] with [late,hj,mid,left]
        · exact .orI₂ (free_middle mid left late inside)
        exact .orI₂ (step_free hj (.orI₂ (.orI₁ (.andI (lt_of_lt_of_le left out) out))))
      exact .orI₁ (.orI₂ (.orI₂ right))
    exact .orI₁ (.orI₂ (.orI₁ eq.eqSymm))
  exact .orI₁ (.orI₁ early)

theorem axis_at (h : Γ ⊢[PRAAx] fixedAxes q r k f A) (hl : Γ ⊢[PRAAx] lt l f)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (a : Γ ⊢[PRAAx] axis r k i j) :
    Γ ⊢[PRAAx] cell q (dimension r k) A l i j ≐ eqb i j := by
  have p : Γ ⊢[PRAAx] axisPlace q r k A l := by
    ipra_elim h at l with [hl] using [fixedAxes,subst_axisPlace]
  have b : Γ ⊢[PRAAx] axisRow q r k A l i := by
    ipra_elim p at i with [hi] using [axisPlace,subst_dimension,subst_axisRow]
  ipra_elim b at j with [hj,a] using [axisRow,subst_dimension,subst_axis,subst_cell,subst_eqb]

theorem accepted_of_axes (hq : Γ ⊢[PRAAx] le two q)
    (v : Γ ⊢[PRAAx] Tuple.valid q (dimension r k) f A) (h : Γ ⊢[PRAAx] fixedAxes q r k f A) :
    Γ ⊢[PRAAx] accepted q r k f (Tuple.index q (dimension r k) f A) := by
  refine .andI (Tuple.index_lt hq v) ?_
  unfold keep params
  apply Tuple.Fixed.filter_of_agrees
  ipra_rw [Tuple.code_index hq v] using [Tuple.Fixed.subst_agrees]
  unfold Tuple.Fixed.agrees Tuple.Fixed.slot Tuple.Fixed.row
  ipra_enter [hl,hi,hj] with [hq,h] using [subst_dimension,Tuple.Fixed.subst_field,
    Tuple.subst_origin,subst_fixedAxes]
  ipra_cases axis_or_free (var 1) hj as [a,free] with [hq,hl,hi,hj,h]
  · unfold Tuple.Fixed.field
    refine congrMul (.eqRefl _) ?_
    ipra_rw [Tuple.origin_get _ hq hl] using [Combinatorics.WeightedTests.ResiduePivot.subst_digit]
    exact (entry_cell _ _ _ _ _).eqTrans ((axis_at h hl hi hj a).eqTrans (entry_identity hq hi hj).eqSymm)
  have hit := (mask_at _ _ _ _).eqTrans free
  unfold Tuple.Fixed.field
  exact ((congrMul hit (.eqRefl _)).eqTrans (zero_mul _)).eqTrans
    ((congrMul hit (.eqRefl _)).eqTrans (zero_mul _)).eqSymm

#print axioms accepted_of_axes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
