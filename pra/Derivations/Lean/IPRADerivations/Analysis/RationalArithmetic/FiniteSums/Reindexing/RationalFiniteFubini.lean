import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Core.BinderTactics

/-! Exact interchange of two finite scalar rational sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteFubini

open_ipra
open RationalFiniteSum (sum sum_well_formed)
open RationalGaussianEmbedding (embed scalarZero)
open RationalGaussianRealPart (embedBody embed_sum embed_congr)
open GaussianRationalFubini (rowBody columnBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (a : PTm 3) (i M x : PTm n) : PTm n := sum (rowBody a) M (pairT i x)
def column (a : PTm 3) (j N x : PTm n) : PTm n := sum (columnBody a) N (pairT j x)

ipra_subst row
ipra_subst column

def rowSumBody (a : PTm 3) : PTm 2 := row a (var 0) (fstT (var 1)) (sndT (var 1))
def columnSumBody (a : PTm 3) : PTm 2 := column a (var 0) (fstT (var 1)) (sndT (var 1))

theorem row_sum_at (a : PTm 3) (i M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowSumBody a) i (pairT M x) ≐ row a i M x := by
  simp only [rowSumBody, inst2, subst_row, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact RationalSumSegments.sum_congr _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem column_sum_at (a : PTm 3) (j N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSumBody a) j (pairT N x) ≐ column a j N x := by
  simp only [columnSumBody, inst2, subst_column, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact RationalSumSegments.sum_congr _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

def rowFirst (a : PTm 3) (N M x : PTm n) : PTm n := sum (rowSumBody a) N (pairT M x)
def columnFirst (a : PTm 3) (N M x : PTm n) : PTm n := sum (columnSumBody a) M (pairT N x)

ipra_subst rowFirst
ipra_subst columnFirst

private theorem embed_row (a : PTm 3) (i M x : PTm n) :
    Γ ⊢[PRAAx] embed (row a i M x) ≐ GaussianRationalFubini.row (embed a) i M x := by
  simpa only [row, GaussianRationalFubini.row, rowBody, embedBody, RationalGaussianEmbedding.subst_embed]
    using embed_sum (rowBody a) M (pairT i x)

private theorem embed_column (a : PTm 3) (j N x : PTm n) :
    Γ ⊢[PRAAx] embed (column a j N x) ≐ GaussianRationalFubini.column (embed a) j N x := by
  simpa only [column, GaussianRationalFubini.column, columnBody, embedBody, RationalGaussianEmbedding.subst_embed]
    using embed_sum (columnBody a) N (pairT j x)

private theorem embed_row_first (a : PTm 3) (N M x : PTm n) :
    Γ ⊢[PRAAx] embed (rowFirst a N M x) ≐ GaussianRationalFubini.rowFirst (embed a) N M x := by
  refine (embed_sum (rowSumBody a) N (pairT M x)).eqTrans ?_
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] using [subst_pairT]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have read := embed_congr (row_sum_at (Γ := Δ) a (var 0) (Syn.shift M) (Syn.shift x))
  have middle := embed_row (Γ := Δ) a (var 0) (Syn.shift M) (Syn.shift x)
  have last := GaussianRationalFubini.row_sum_at (Γ := Δ) (embed a) (var 0) (Syn.shift M) (Syn.shift x)
  have entry : inst2 (embedBody (rowSumBody a)) (var 0) (pairT (Syn.shift M) (Syn.shift x)) =
      embed (inst2 (rowSumBody a) (var 0) (pairT (Syn.shift M) (Syn.shift x))) := by
    simp only [embedBody, inst2, RationalGaussianEmbedding.subst_embed]
  rw [show Syn.subst (fun i => var i.succ) M = Syn.shift M by rfl,
    show Syn.subst (fun i => var i.succ) x = Syn.shift x by rfl, entry]
  simpa only [GaussianRationalFubini.row_sum_body_at, Syn.shift, Δ]
    using read.eqTrans (middle.eqTrans last.eqSymm)

private theorem embed_column_first (a : PTm 3) (N M x : PTm n) :
    Γ ⊢[PRAAx] embed (columnFirst a N M x) ≐ GaussianRationalFubini.columnFirst (embed a) N M x := by
  refine (embed_sum (columnSumBody a) M (pairT N x)).eqTrans ?_
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] using [subst_pairT]
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have read := embed_congr (column_sum_at (Γ := Δ) a (var 0) (Syn.shift N) (Syn.shift x))
  have middle := embed_column (Γ := Δ) a (var 0) (Syn.shift N) (Syn.shift x)
  have last := GaussianRationalFubini.column_sum_at (Γ := Δ) (embed a) (var 0) (Syn.shift N) (Syn.shift x)
  have entry : inst2 (embedBody (columnSumBody a)) (var 0) (pairT (Syn.shift N) (Syn.shift x)) =
      embed (inst2 (columnSumBody a) (var 0) (pairT (Syn.shift N) (Syn.shift x))) := by
    simp only [embedBody, inst2, RationalGaussianEmbedding.subst_embed]
  rw [show Syn.subst (fun i => var i.succ) N = Syn.shift N by rfl,
    show Syn.subst (fun i => var i.succ) x = Syn.shift x by rfl, entry]
  simpa only [GaussianRationalFubini.column_sum_body_at, Syn.shift, Δ]
    using read.eqTrans (middle.eqTrans last.eqSymm)

/-- The scalar rational folds return the same canonical code in either order. -/
theorem fubini (a : PTm 3) (N M x : PTm n) : Γ ⊢[PRAAx] rowFirst a N M x ≐ columnFirst a N M x := by
  let r := rowFirst a N M x
  let c := columnFirst a N M x
  have exactFold := (embed_row_first (Γ := Γ) a N M x).eqTrans
    ((GaussianRationalFubini.fubini (embed a) N M x).eqTrans (embed_column_first a N M x).eqSymm)
  have canonicalR := RationalNormalForm.normalize_fixed_point r (sum_well_formed (Γ := Γ) (rowSumBody a) N (pairT M x))
  have canonicalC := RationalNormalForm.normalize_fixed_point c (sum_well_formed (Γ := Γ) (columnSumBody a) M (pairT N x))
  have read := (fst_pair (RationalArithmetic.recode r) scalarZero).eqSymm.eqTrans
    ((congrFst exactFold).eqTrans (fst_pair (RationalArithmetic.recode c) scalarZero))
  exact canonicalR.eqSymm.eqTrans (read.eqTrans canonicalC)

#print axioms fubini

end LeanProofs.IPRA.Analysis.RationalFiniteFubini
