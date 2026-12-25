import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStructureTable

/-! # Integral structure tables from integral basis products

Each entry of a multiplication matrix comes from one column of the
given product program. Its denominator is therefore one. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalStructureTable

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_at)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d x i k r : PTm n}

def integerColumns (T : PTm 3) (d x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift d)) ⟶
    integerRect (inst3 T (var 1) (var 0) (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift d)) one))

ipra_subst integerColumns [Syn.subst_shift,Syn.shift_subst,subst_integerRect,subst_inst3]

theorem integer_column_at (T : PTm 3) (h : Γ ⊢[PRAAx] integerColumns T d x)
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] integerRect (inst3 T i k x) d one := by
  ipra_elim h at i with [hi] using
    [integerColumns,Syn.subst_shift,Syn.shift_subst,subst_integerRect,subst_inst3]
    at k with [hk] using [subst_integerRect,subst_inst3,Syn.subst_subst]

private theorem integer_cell (T : PTm 3) (h : Γ ⊢[PRAAx] integerColumns T d x)
    (hi : Γ ⊢[PRAAx] lt i d) (hr : Γ ⊢[PRAAx] lt r d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] denominatorOf (cell (entry (table T d x) i) r k) ≐ one := by
  ipra_rw [table_at T x hi hk hr] using [subst_denominatorOf]
  exact integer_at (integer_column_at T h hi hk) hr (le_refl one)

theorem table_integer (T : PTm 3) (d x : PTm n) (h : Γ ⊢[PRAAx] integerColumns T d x) :
    Γ ⊢[PRAAx] integerBasis (table T d x) d := by
  unfold integerBasis integerMatrix integerRow
  ipra_enter [hi,hr,hk] with [h] using
    [subst_integerColumns,subst_denominatorOf,subst_cell,subst_entry,subst_table]
  exact integer_cell T h hi hr hk

#print axioms subst_integerColumns
#print axioms integer_column_at
#print axioms table_integer

end LeanProofs.IPRA.Analysis.RationalStructureTable
