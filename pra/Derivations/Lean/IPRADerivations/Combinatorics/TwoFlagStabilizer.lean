import IPRADerivations.Combinatorics.TwoFlagMatching
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.ProductFactors
import IPRADerivations.Core.SumTactics

/-! # Two-flag Bruhat/parabolic stabilizer factorization and matching specialization in iPRA

Pure `Combinatorics/` module (zero direct `Analysis/`, `AnalyticNumberTheory/`, or `GRH/` imports;
zero transitive `GRH/` imports; zero `sorryAx`; standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`)) extending `ParabolicFlags` and `TwoFlagMatching`
(`single_place_packets.md`, §"Squarefree labels by pairs of flags", lines 175–194 & item 5):

1. **Section 1 — Four-way strict-upper cell-area decomposition and transpose symmetries**:
   - `vecSum_mul_decomp`: 1D bilinear split of `(∑_{j < c} u_j)(∑_{j < c} v_j)` into diagonal,
     strict lower-left, and strict upper-right sums.
   - Four disjoint block areas for an `r × c` contingency array `A`:
     `rowUpperArea` (`h = i, l < j`), `colUpperArea` (`h < i, l = j`),
     `domUpperArea` (`h < i, l < j`, dominant pairs `a_{h,l} a_{i,j}`), and
     `invUpperArea` (`h < i, l < j`, Bruhat inversions `a_{h,j} a_{i,l}`).
   - `upperArea_rowSums_decomp`, transpose symmetries (`rowUpperArea_transpose`,
     `colUpperArea_transpose`, `domUpperArea_transpose`, `invUpperArea_transpose`), and
     `upperArea_colSums_decomp`.

2. **Section 2 — Two-flag stabilizer order and exact Bruhat orbit-stabilizer factorization**:
   - `cellProdGLOrder`, `prodRowQMultinomial`, `prodColQMultinomial`, `twoFlagStabOrder`.
   - `cellProdGLOrder_transpose`, `twoFlagStabOrder_transpose`.
   - `compProdGLOrder_rows_split`, `parabolicStab_twoFlag_row`, `glOrder_twoFlag_row`,
     `parabolicStab_twoFlag_col`, `glOrder_twoFlag_col`.
   - `glOrder_pos`, `cellProdGLOrder_pos`, `twoFlagStabOrder_pos` (for `2 ≤ Q`), and
     `twoFlag_qMultinomial_symmetry`.

3. **Section 3 — Unsplit (matching) specialization and diagonal identity stabilizer**:
   - 1D unsplit lemmas (for `2 ≤ Q`): `qMultinomial_eq_one_of_unsplit`,
     `compProdGLOrder_eq_of_unsplit`.
   - 2D unsplit-matching theorems: `rowUpperArea_of_unsplit`,
     `prodRowQMultinomial_of_unsplit`, `twoFlag_unsplit_stabilizer`.
   - Square diagonal specialization: `twoFlag_diagonal_stabilizer` (for `1 ≤ Q`). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Combinatorics.TwoFlagStabilizer

open_ipra
open LeanProofs.IPRA.Combinatorics.GaussianBinomial
  (qFactorial qFactorial_pos qBinom qBinom_zero_right qBinom_self)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (compSum upperArea compProdGLOrder qMultinomial qMultinomialBody
   qMultinomialBody_at parabolicStabOrder glOrder glOrder_congr glOrder_parabolic
   vecSum vecOffDiag vecOffDiagBody vecOffDiagBody_at unique_nonempty_cell_of_unsplit
   upperAreaStep upperAreaStep_at)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (cellVal subst_cellVal transposeCell transposeCell_at rowSum rowOffDiag colSum subst_colSum
   colOffDiag rowSumBody colSumBody rowSumBody_at colSumBody_at totalByRows totalByCols
   contingency_fubini unsplitRows unsplitCols unsplitRows_at unsplitCols_at)
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase powers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem congrPair {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

private theorem pw_one_le_local {Q : PTm n} (hQ : Γ ⊢[PRAAx] le one Q) (k : PTm n) :
    Γ ⊢[PRAAx] le one (pw Q k) :=
  pw_one_le hQ k

private theorem qBinom_congr_local {Q m₁ m₂ k₁ k₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] qBinom Q m₁ k₁ ≐ qBinom Q m₂ k₂ :=
  congrMul (Common.congrEqb (congrMonus hk hm) (.eqRefl zero))
    (congrAp2 quoF (GaussianBinomial.qFactorial_congr (.eqRefl Q) hm)
      (congrMul (GaussianBinomial.qFactorial_congr (.eqRefl Q) hk)
        (GaussianBinomial.qFactorial_congr (.eqRefl Q) (congrMonus hm hk))))

private theorem transposeCell_transposeCell_at (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] cellVal (transposeCell A) j i x ≐ cellVal A i j x := by
  exact transposeCell_at A i j x

private theorem rowSum_transpose_eq_colSum (A : PTm 2) (r j x : PTm n) :
    Γ ⊢[PRAAx] rowSum (transposeCell A) r j x ≐ colSum A r j x :=
  .eqRefl _

private theorem colSum_transpose_eq_rowSum (A : PTm 2) (c i x : PTm n) :
    Γ ⊢[PRAAx] colSum (transposeCell A) c i x ≐ rowSum A c i x := by
  unfold colSum rowSum vecSum
  refine sum_congr_bounded (transposeCell (transposeCell A)) A (pairT i x) (pairT i x) c ?_
  ipra_enter [hj] using [subst_inst2, subst_pairT]
  ipra_scope j sh Δ shifting [i, x]
  exact (transposeCell_at (transposeCell A) j i' x').eqTrans (transposeCell_at A i' j x')

private theorem rowOffDiag_transpose_eq_colOffDiag (A : PTm 2) (r j x : PTm n) :
    Γ ⊢[PRAAx] rowOffDiag (transposeCell A) r j x ≐ colOffDiag A r j x :=
  .eqRefl _

private theorem colOffDiag_transpose_eq_rowOffDiag (A : PTm 2) (c i x : PTm n) :
    Γ ⊢[PRAAx] colOffDiag (transposeCell A) c i x ≐ rowOffDiag A c i x := by
  unfold colOffDiag rowOffDiag vecOffDiag
  refine sum_congr_bounded (vecOffDiagBody (transposeCell (transposeCell A))) (vecOffDiagBody A)
    (pairT i x) (pairT i x) c ?_
  ipra_enter [hj] using [subst_inst2, subst_pairT]
  ipra_scope j sh Δ shifting [i, x]
  have h1 := vecOffDiagBody_at (Γ := Δ) (transposeCell (transposeCell A)) j (pairT i' x')
  have h2 := vecOffDiagBody_at (Γ := Δ) A j (pairT i' x')
  have hsum : Δ ⊢[PRAAx] vecSum (transposeCell (transposeCell A)) j (pairT i' x') ≐
      vecSum A j (pairT i' x') := colSum_transpose_eq_rowSum A j i' x'
  have hval : Δ ⊢[PRAAx] inst2 (transposeCell (transposeCell A)) j (pairT i' x') ≐
      inst2 A j (pairT i' x') :=
    (transposeCell_at (transposeCell A) j i' x').eqTrans (transposeCell_at A i' j x')
  exact h1.eqTrans ((congrMul hsum hval).eqTrans h2.eqSymm)

private def ptEqProp (f g : PTm 2) {m : ℕ} (s x y : PTm m) : Fm PTm m :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))

private theorem subst_ptEqProp {m k : ℕ} (σ : Fin m → PTm k) (f g : PTm 2) (s x y : PTm m) :
    (ptEqProp f g s x y).subst σ = ptEqProp f g (Syn.subst σ s) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [ptEqProp, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem ptEqProp_at {m : ℕ} {Δ : List (Fm PTm m)} {f g : PTm 2} {s x y t : PTm m}
    (h : Δ ⊢[PRAAx] ptEqProp f g s x y) (ht : Δ ⊢[PRAAx] lt t s) :
    Δ ⊢[PRAAx] inst2 f t x ≐ inst2 g t y := by
  have ha : Δ ⊢[PRAAx] lt t s ⟶ inst2 f t x ≐ inst2 g t y := by
    simpa only [ptEqProp, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE t
  exact ha.impE ht

private theorem upperAreaStep_congr_bounded (f g : PTm 2) (x y s : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] upperArea f s x ≐ upperArea g s y := by
  change Γ ⊢[PRAAx] ptEqProp f g s x y at h
  unfold upperArea
  refine sum_congr_bounded (upperAreaStep f) (upperAreaStep g) x y s ?_
  ipra_enter [hj] with [h] using [subst_inst2, subst_ptEqProp]
  ipra_scope j sh Δ shifting [s, x, y]
  have hsum : Δ ⊢[PRAAx] compSum f j x' ≐ compSum g j y' := by
    unfold compSum
    refine sum_congr_bounded f g x' y' j ?_
    ipra_enter [hl] with [h, hj] using [subst_inst2, subst_ptEqProp]
    ipra_scope l sh₂ Δ₂ shifting [j, s', x', y']
    exact ptEqProp_at h (lt_of_lt_of_le hl (le_of_lt hj))
  have hval : Δ ⊢[PRAAx] inst2 f j x' ≐ inst2 g j y' := ptEqProp_at h hj
  exact (upperAreaStep_at f j x').eqTrans
    ((congrMul hsum hval).eqTrans (upperAreaStep_at g j y').eqSymm)

private theorem totalByCols_transpose_eq_totalByRows (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] totalByCols (transposeCell A) c r x ≐ totalByRows A r c x := by
  unfold totalByCols totalByRows
  refine sum_congr_bounded (colSumBody (transposeCell A)) (rowSumBody A)
    (pairT c x) (pairT c x) r ?_
  ipra_enter [hi] using [subst_inst2, subst_pairT]
  ipra_scope i sh Δ shifting [c, x]
  exact (colSumBody_at (transposeCell A) i c' x').eqTrans
    ((colSum_transpose_eq_rowSum A c' i x').eqTrans (rowSumBody_at A i c' x').eqSymm)

-- ============================================================================
-- Section 1: Four-way strict-upper cell-area decomposition
-- ============================================================================

section AreaDecomposition

/-- `PTm 2` body for `j ↦ u(j, x) * v(j, y)` packed with parameter `⟨x, y⟩`. -/
def bilDiagBody (u v : PTm 2) : PTm 2 :=
  inst2 u (var 0) (fstT (var 1)) * inst2 v (var 0) (sndT (var 1))

/-- `PTm 2` body for `j ↦ (∑_{l < j} u(l, x)) * v(j, y)` packed with parameter `⟨x, y⟩`. -/
def bilLowBody (u v : PTm 2) : PTm 2 :=
  ap2 (sumF u) (var 0) (fstT (var 1)) * inst2 v (var 0) (sndT (var 1))

/-- `PTm 2` body for `j ↦ u(j, x) * (∑_{l < j} v(l, y))` packed with parameter `⟨x, y⟩`. -/
def bilHighBody (u v : PTm 2) : PTm 2 :=
  inst2 u (var 0) (fstT (var 1)) * ap2 (sumF v) (var 0) (sndT (var 1))

theorem bilDiagBody_at (u v : PTm 2) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (bilDiagBody u v) j (pairT x y) ≐ inst2 u j x * inst2 v j y := by
  unfold bilDiagBody
  rw [inst2]
  simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (congrInst2 u (.eqRefl j) (fst_pair x y)) (congrInst2 v (.eqRefl j) (snd_pair x y))

theorem bilLowBody_at (u v : PTm 2) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (bilLowBody u v) j (pairT x y) ≐ vecSum u j x * inst2 v j y := by
  unfold bilLowBody vecSum
  rw [inst2]
  simp only [PTm.subst_mul, subst_inst2, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (congrAp2 (sumF u) (.eqRefl j) (fst_pair x y)) (congrInst2 v (.eqRefl j) (snd_pair x y))

theorem bilHighBody_at (u v : PTm 2) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (bilHighBody u v) j (pairT x y) ≐ inst2 u j x * vecSum v j y := by
  unfold bilHighBody vecSum
  rw [inst2]
  simp only [PTm.subst_mul, subst_inst2, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (congrInst2 u (.eqRefl j) (fst_pair x y)) (congrAp2 (sumF v) (.eqRefl j) (snd_pair x y))

/-- 1. **1D bilinear product split**:
`(∑_{j < c} u_j)(∑_{j < c} v_j) = ∑ u_j v_j + ∑ (∑_{l<j} u_l) v_j + ∑ u_j (∑_{l<j} v_l)`. -/
theorem vecSum_mul_decomp (u v : PTm 2) (c x y : PTm n) :
    Γ ⊢[PRAAx] vecSum u c x * vecSum v c y ≐
      ap2 (sumF (bilDiagBody u v)) c (pairT x y) +
      ap2 (sumF (bilLowBody u v)) c (pairT x y) +
      ap2 (sumF (bilHighBody u v)) c (pairT x y) := by
  unfold vecSum
  ipra_induct c using [PTm.subst_mul, PTm.subst_add, subst_ap2, subst_pairT]
  · have hL := (congrMul (sum_zero (Γ := Γ) u x) (sum_zero v y)).eqTrans (zero_mul zero)
    have hR := (congrAdd (congrAdd (sum_zero (Γ := Γ) (bilDiagBody u v) (pairT x y))
        (sum_zero (bilLowBody u v) (pairT x y)))
        (sum_zero (bilHighBody u v) (pairT x y))).eqTrans
      ((congrAdd (add_zero zero) (.eqRefl zero)).eqTrans (add_zero zero))
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] using [PTm.subst_mul, PTm.subst_add, subst_ap2, subst_pairT]
    ipra_scope j sh Δ shifting [x, y]
    let U := ap2 (sumF u) j x'
    let V := ap2 (sumF v) j y'
    let uj := inst2 u j x'
    let vj := inst2 v j y'
    have hL := (congrMul (sum_succ (Γ := Δ) u j x') (sum_succ v j y')).eqTrans
      (show Δ ⊢[PRAAx] (U + uj) * (V + vj) ≐ U * V + uj * vj + U * vj + uj * V by ipra_ring)
    have hL2 := hL.eqTrans (congrAdd (congrAdd (congrAdd ih (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
    have hd := (sum_succ (Γ := Δ) (bilDiagBody u v) j (pairT x' y')).eqTrans
      (congrAdd (.eqRefl _) (bilDiagBody_at u v j x' y'))
    have hl := (sum_succ (Γ := Δ) (bilLowBody u v) j (pairT x' y')).eqTrans
      (congrAdd (.eqRefl _) (bilLowBody_at u v j x' y'))
    have hh := (sum_succ (Γ := Δ) (bilHighBody u v) j (pairT x' y')).eqTrans
      (congrAdd (.eqRefl _) (bilHighBody_at u v j x' y'))
    refine hL2.eqTrans (.eqTrans ?_ (congrAdd (congrAdd hd hl) hh).eqSymm)
    dsimp only [U, V, uj, vj, vecSum, j, x', y', sh, Syn.shift]
    ipra_ring

/-- Body for `i ↦ rowOffDiag A c i x`, packed with `⟨c, x⟩`. -/
def rowUpperBody (A : PTm 2) : PTm 2 :=
  rowOffDiag A (fstT (var 1)) (var 0) (sndT (var 1))

/-- Body for `j ↦ colOffDiag A r j x`, packed with `⟨r, x⟩`. -/
def colUpperBody (A : PTm 2) : PTm 2 :=
  colOffDiag A (fstT (var 1)) (var 0) (sndT (var 1))

/-- `∑_{i < r} rowOffDiag A c i x` (same-row pairs `h = i, l < j`). -/
def rowUpperArea (A : PTm 2) (r c x : PTm n) : PTm n :=
  ap2 (sumF (rowUpperBody A)) r (pairT c x)

/-- `∑_{j < c} colOffDiag A r j x` (same-column pairs `h < i, l = j`). -/
def colUpperArea (A : PTm 2) (r c x : PTm n) : PTm n :=
  ap2 (sumF (colUpperBody A)) c (pairT r x)

ipra_subst rowUpperArea [subst_ap2, subst_pairT]
ipra_subst colUpperArea [subst_ap2, subst_pairT]

theorem rowUpperBody_at (A : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowUpperBody A) i (pairT c x) ≐ rowOffDiag A c i x := by
  ipra_eval [rowUpperBody, rowOffDiag, vecOffDiag]

theorem colUpperBody_at (A : PTm 2) (j r x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colUpperBody A) j (pairT r x) ≐ colOffDiag A r j x := by
  ipra_eval [colUpperBody, colOffDiag, vecOffDiag]

/-- `PTm 3` kernel `(i, j, x) ↦ colSum A i j x * cellVal A i j x`. -/
def diagCellBody (A : PTm 2) : PTm 3 :=
  colSum A (var 0) (var 1) (var 2) * cellVal A (var 0) (var 1) (var 2)

/-- `PTm 3` kernel `(i, j, x) ↦ (∑_{l < j} colSum A i l x) * cellVal A i j x`. -/
def domCellBody (A : PTm 2) : PTm 3 :=
  vecSum (colSumBody A) (var 1) (pairT (var 0) (var 2)) * cellVal A (var 0) (var 1) (var 2)

/-- `PTm 3` kernel `(i, j, x) ↦ colSum A i j x * (∑_{l < j} cellVal A i l x)`. -/
def invCellBody (A : PTm 2) : PTm 3 :=
  colSum A (var 0) (var 1) (var 2) * vecSum A (var 1) (pairT (var 0) (var 2))

theorem diagCellBody_at (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (diagCellBody A) i j x ≐ colSum A i j x * cellVal A i j x := by
  ipra_eval [diagCellBody, subst_colSum, subst_cellVal]

theorem domCellBody_at (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (domCellBody A) i j x ≐
      totalByCols A i j x * cellVal A i j x := by
  ipra_eval [domCellBody, totalByCols, vecSum, subst_cellVal, subst_ap2, subst_pairT]

theorem invCellBody_at (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (invCellBody A) i j x ≐
      colSum A i j x * rowSum A j i x := by
  ipra_eval [invCellBody, rowSum, vecSum, subst_colSum, subst_ap2, subst_pairT]

/-- `∑_{i < r} ∑_{j < c} (∑_{h < i, l < j} a_{h,l}) * a_{i,j}` (dominant block area). -/
def domUpperArea (A : PTm 2) (r c x : PTm n) : PTm n :=
  ap2 (sumF (oB (domCellBody A))) r (pairT c x)

/-- `∑_{i < r} ∑_{j < c} (∑_{h < i} a_{h,j}) * (∑_{l < j} a_{i,l})` (Bruhat inversion area). -/
def invUpperArea (A : PTm 2) (r c x : PTm n) : PTm n :=
  ap2 (sumF (oB (invCellBody A))) r (pairT c x)

ipra_subst domUpperArea [subst_ap2, subst_pairT]
ipra_subst invUpperArea [subst_ap2, subst_pairT]

private theorem diag_sum_eq_colUpperArea (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (diagCellBody A))) r (pairT c x) ≐ colUpperArea A r c x := by
  refine (fubini (diagCellBody A) r c x).eqTrans ?_
  unfold colUpperArea
  refine sum_congr_bounded (pB (diagCellBody A)) (colUpperBody A)
    (pairT r x) (pairT r x) c ?_
  ipra_enter [hj] using [subst_inst2, subst_pairT]
  ipra_scope j sh Δ shifting [r, x]
  refine (pB_at (diagCellBody A) j r' x').eqTrans
    (.eqTrans ?_ (colUpperBody_at A j r' x').eqSymm)
  unfold colOffDiag vecOffDiag
  refine sum_congr_bounded (colB (diagCellBody A)) (vecOffDiagBody (transposeCell A))
    (pairT j x') (pairT j x') r' ?_
  ipra_enter [hi] using [subst_inst2, subst_pairT]
  ipra_scope i sh₂ Δ₂ shifting [j, x']
  exact (Fubini.col_pt (diagCellBody A) i j' x'').eqTrans
    ((diagCellBody_at A i j' x'').eqTrans
      ((congrMul (.eqRefl _) (transposeCell_at A i j' x'').eqSymm).eqTrans
        (vecOffDiagBody_at (transposeCell A) i (pairT j' x'')).eqSymm))

/-- 2. **Row-parabolic four-way area decomposition**:
`upperArea (rowSumBody A) r ⟨c, x⟩ ≐ colUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x`. -/
theorem upperArea_rowSums_decomp (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] upperArea (rowSumBody A) r (pairT c x) ≐
      colUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x := by
  let S1 := ap2 (sumF (oB (diagCellBody A))) r (pairT c x)
  let S2 := domUpperArea A r c x
  let S3 := invUpperArea A r c x
  have h123 : Γ ⊢[PRAAx] upperArea (rowSumBody A) r (pairT c x) ≐ S1 + S2 + S3 := by
    unfold upperArea S1 S2 S3 domUpperArea invUpperArea
    ipra_induct r using [subst_ap2, subst_pairT, PTm.subst_add]
    · have hL := sum_zero (Γ := Γ) (upperAreaStep (rowSumBody A)) (pairT c x)
      have hR := (congrAdd (congrAdd (sum_zero (Γ := Γ) (oB (diagCellBody A)) (pairT c x))
          (sum_zero (oB (domCellBody A)) (pairT c x)))
          (sum_zero (oB (invCellBody A)) (pairT c x))).eqTrans
        ((congrAdd (add_zero zero) (.eqRefl zero)).eqTrans (add_zero zero))
      exact hL.eqTrans hR.eqSymm
    · ipra_step [ih] using [subst_ap2, subst_pairT, PTm.subst_add]
      ipra_scope i sh Δ shifting [c, x]
      have hstepL := (sum_succ (Γ := Δ) (upperAreaStep (rowSumBody A)) i (pairT c' x')).eqTrans
        (congrAdd (.eqRefl _) (upperAreaStep_at (rowSumBody A) i (pairT c' x')))
      have hterm : Δ ⊢[PRAAx]
          compSum (rowSumBody A) i (pairT c' x') * inst2 (rowSumBody A) i (pairT c' x') ≐
          vecSum (colSumBody A) c' (pairT i x') * vecSum A c' (pairT i x') :=
        congrMul (contingency_fubini A i c' x') (rowSumBody_at A i c' x')
      have hsplit := vecSum_mul_decomp (Γ := Δ) (colSumBody A) A c' (pairT i x') (pairT i x')
      have hD : Δ ⊢[PRAAx]
          ap2 (sumF (bilDiagBody (colSumBody A) A)) c' (pairT (pairT i x') (pairT i x')) ≐
          inst2 (oB (diagCellBody A)) i (pairT c' x') := by
        refine .eqTrans ?_ (oB_at (diagCellBody A) i c' x').eqSymm
        refine sum_congr_bounded (bilDiagBody (colSumBody A) A) (rowB (diagCellBody A))
          (pairT (pairT i x') (pairT i x')) (pairT i x') c' ?_
        ipra_enter [hj] using [subst_inst2, subst_pairT]
        ipra_scope j sh₂ Δ₂ shifting [i, x']
        exact (bilDiagBody_at (colSumBody A) A j (pairT i' x'') (pairT i' x'')).eqTrans
          ((congrMul (colSumBody_at A j i' x'') (.eqRefl _)).eqTrans
            ((diagCellBody_at A i' j x'').eqSymm.eqTrans
              (Fubini.row_pt (diagCellBody A) i' j x'').eqSymm))
      have hLo : Δ ⊢[PRAAx]
          ap2 (sumF (bilLowBody (colSumBody A) A)) c' (pairT (pairT i x') (pairT i x')) ≐
          inst2 (oB (domCellBody A)) i (pairT c' x') := by
        refine .eqTrans ?_ (oB_at (domCellBody A) i c' x').eqSymm
        refine sum_congr_bounded (bilLowBody (colSumBody A) A) (rowB (domCellBody A))
          (pairT (pairT i x') (pairT i x')) (pairT i x') c' ?_
        ipra_enter [hj] using [subst_inst2, subst_pairT]
        ipra_scope j sh₂ Δ₂ shifting [i, x']
        exact (bilLowBody_at (colSumBody A) A j (pairT i' x'') (pairT i' x'')).eqTrans
          ((domCellBody_at A i' j x'').eqSymm.eqTrans
            (Fubini.row_pt (domCellBody A) i' j x'').eqSymm)
      have hHi : Δ ⊢[PRAAx]
          ap2 (sumF (bilHighBody (colSumBody A) A)) c' (pairT (pairT i x') (pairT i x')) ≐
          inst2 (oB (invCellBody A)) i (pairT c' x') := by
        refine .eqTrans ?_ (oB_at (invCellBody A) i c' x').eqSymm
        refine sum_congr_bounded (bilHighBody (colSumBody A) A) (rowB (invCellBody A))
          (pairT (pairT i x') (pairT i x')) (pairT i x') c' ?_
        ipra_enter [hj] using [subst_inst2, subst_pairT]
        ipra_scope j sh₂ Δ₂ shifting [i, x']
        exact (bilHighBody_at (colSumBody A) A j (pairT i' x'') (pairT i' x'')).eqTrans
          ((congrMul (colSumBody_at A j i' x'') (.eqRefl _)).eqTrans
            ((invCellBody_at A i' j x'').eqSymm.eqTrans
              (Fubini.row_pt (invCellBody A) i' j x'').eqSymm))
      have hL := hstepL.eqTrans
        (congrAdd ih (hterm.eqTrans (hsplit.eqTrans (congrAdd (congrAdd hD hLo) hHi))))
      have hR := congrAdd (congrAdd
        (sum_succ (Γ := Δ) (oB (diagCellBody A)) i (pairT c' x'))
        (sum_succ (Γ := Δ) (oB (domCellBody A)) i (pairT c' x')))
        (sum_succ (Γ := Δ) (oB (invCellBody A)) i (pairT c' x'))
      refine hL.eqTrans (.eqTrans ?_ hR.eqSymm)
      dsimp only [i, c', x', sh, Syn.shift, inst2]
      ipra_ring
  exact h123.eqTrans
    (congrAdd (congrAdd (diag_sum_eq_colUpperArea A r c x) (.eqRefl _)) (.eqRefl _))

/-- 3. Transpose symmetry: `rowUpperArea (transposeCell A) c r x ≐ colUpperArea A r c x`. -/
theorem rowUpperArea_transpose (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] rowUpperArea (transposeCell A) c r x ≐ colUpperArea A r c x := by
  unfold rowUpperArea colUpperArea
  refine sum_congr_bounded (rowUpperBody (transposeCell A)) (colUpperBody A)
    (pairT r x) (pairT r x) c ?_
  ipra_enter [hj] using [subst_inst2, subst_pairT]
  ipra_scope j sh Δ shifting [r, x]
  exact (rowUpperBody_at (transposeCell A) j r' x').eqTrans
    ((rowOffDiag_transpose_eq_colOffDiag A r' j x').eqTrans
      (colUpperBody_at A j r' x').eqSymm)

/-- 4. Transpose symmetry: `colUpperArea (transposeCell A) c r x ≐ rowUpperArea A r c x`. -/
theorem colUpperArea_transpose (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] colUpperArea (transposeCell A) c r x ≐ rowUpperArea A r c x := by
  unfold colUpperArea rowUpperArea
  refine sum_congr_bounded (colUpperBody (transposeCell A)) (rowUpperBody A)
    (pairT c x) (pairT c x) r ?_
  ipra_enter [hi] using [subst_inst2, subst_pairT]
  ipra_scope i sh Δ shifting [c, x]
  exact (colUpperBody_at (transposeCell A) i c' x').eqTrans
    ((colOffDiag_transpose_eq_rowOffDiag A c' i x').eqTrans
      (rowUpperBody_at A i c' x').eqSymm)

/-- 5. Transpose symmetry: `domUpperArea (transposeCell A) c r x ≐ domUpperArea A r c x`. -/
theorem domUpperArea_transpose (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] domUpperArea (transposeCell A) c r x ≐ domUpperArea A r c x := by
  unfold domUpperArea
  refine (fubini (domCellBody (transposeCell A)) c r x).eqTrans ?_
  refine sum_congr_bounded (pB (domCellBody (transposeCell A))) (oB (domCellBody A))
    (pairT c x) (pairT c x) r ?_
  ipra_enter [hi] using [subst_inst2, subst_pairT]
  ipra_scope i sh Δ shifting [c, x]
  refine (pB_at (domCellBody (transposeCell A)) i c' x').eqTrans
    (.eqTrans ?_ (oB_at (domCellBody A) i c' x').eqSymm)
  refine sum_congr_bounded (colB (domCellBody (transposeCell A)))
    (rowB (domCellBody A)) (pairT i x') (pairT i x') c' ?_
  ipra_enter [hj] using [subst_inst2, subst_pairT]
  ipra_scope j sh₂ Δ₂ shifting [i, x']
  have hL := (Fubini.col_pt (Γ := Δ₂) (domCellBody (transposeCell A)) j i' x'').eqTrans
    (domCellBody_at (transposeCell A) j i' x'')
  have hR := (Fubini.row_pt (Γ := Δ₂) (domCellBody A) i' j x'').eqTrans
    (domCellBody_at A i' j x'')
  have htot := (totalByCols_transpose_eq_totalByRows (Γ := Δ₂) A i' j x'').eqTrans
    (contingency_fubini (Γ := Δ₂) A i' j x'')
  have hval := transposeCell_at (Γ := Δ₂) A i' j x''
  exact hL.eqTrans ((congrMul htot hval).eqTrans hR.eqSymm)

/-- 6. Transpose symmetry: `invUpperArea (transposeCell A) c r x ≐ invUpperArea A r c x`. -/
theorem invUpperArea_transpose (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] invUpperArea (transposeCell A) c r x ≐ invUpperArea A r c x := by
  unfold invUpperArea
  refine (fubini (invCellBody (transposeCell A)) c r x).eqTrans ?_
  refine sum_congr_bounded (pB (invCellBody (transposeCell A))) (oB (invCellBody A))
    (pairT c x) (pairT c x) r ?_
  ipra_enter [hi] using [subst_inst2, subst_pairT]
  ipra_scope i sh Δ shifting [c, x]
  refine (pB_at (invCellBody (transposeCell A)) i c' x').eqTrans
    (.eqTrans ?_ (oB_at (invCellBody A) i c' x').eqSymm)
  refine sum_congr_bounded (colB (invCellBody (transposeCell A)))
    (rowB (invCellBody A)) (pairT i x') (pairT i x') c' ?_
  ipra_enter [hj] using [subst_inst2, subst_pairT]
  ipra_scope j sh₂ Δ₂ shifting [i, x']
  have hL := (Fubini.col_pt (Γ := Δ₂) (invCellBody (transposeCell A)) j i' x'').eqTrans
    (invCellBody_at (transposeCell A) j i' x'')
  have hR := (Fubini.row_pt (Γ := Δ₂) (invCellBody A) i' j x'').eqTrans
    (invCellBody_at A i' j x'')
  have hc := colSum_transpose_eq_rowSum (Γ := Δ₂) A j i' x''
  have hr := rowSum_transpose_eq_colSum (Γ := Δ₂) A i' j x''
  exact hL.eqTrans (((congrMul hc hr).eqTrans (mul_comm _ _)).eqTrans hR.eqSymm)

/-- 7. **Column-parabolic four-way area decomposition**:
`upperArea (colSumBody A) c ⟨r, x⟩ ≐ rowUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x`. -/
theorem upperArea_colSums_decomp (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] upperArea (colSumBody A) c (pairT r x) ≐
      rowUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x := by
  have hcong : Γ ⊢[PRAAx] upperArea (colSumBody A) c (pairT r x) ≐
      upperArea (rowSumBody (transposeCell A)) c (pairT r x) := by
    refine upperAreaStep_congr_bounded (colSumBody A) (rowSumBody (transposeCell A))
      (pairT r x) (pairT r x) c ?_
    ipra_enter [hj] using [subst_inst2, subst_pairT]
    ipra_scope j sh Δ shifting [r, x]
    exact (colSumBody_at A j r' x').eqTrans
      (rowSumBody_at (transposeCell A) j r' x').eqSymm
  exact hcong.eqTrans
    ((upperArea_rowSums_decomp (transposeCell A) c r x).eqTrans
      (congrAdd (congrAdd (colUpperArea_transpose A r c x)
        (domUpperArea_transpose A r c x))
        (invUpperArea_transpose A r c x)))

end AreaDecomposition

-- ============================================================================
-- Section 2: Two-flag stabilizer order and Bruhat orbit-stabilizer identity
-- ============================================================================

section StabilizerFactorization

/-- Body for `i ↦ compProdGLOrder A Q c ⟨i, x⟩`, packed with `⟨Q, ⟨c, x⟩⟩`. -/
def rowProdGLBody (A : PTm 2) : PTm 2 :=
  compProdGLOrder A (fstT (var 1)) (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1))))

/-- `∏_{i < r} ∏_{j < c} |GL_{a_{i,j}}(𝔽_Q)|`. -/
def cellProdGLOrder (A : PTm 2) (Q r c x : PTm n) : PTm n :=
  ap2 (prodF (rowProdGLBody A)) r (pairT Q (pairT c x))

ipra_subst cellProdGLOrder [subst_ap2, subst_pairT]

theorem rowProdGLBody_at (A : PTm 2) (Q c x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowProdGLBody A) i (pairT Q (pairT c x)) ≐
      compProdGLOrder A Q c (pairT i x) := by
  ipra_eval [rowProdGLBody, compProdGLOrder, subst_ap2, subst_pairT]

/-- Body for `i ↦ qMultinomial A Q c ⟨i, x⟩`, packed with `⟨Q, ⟨c, x⟩⟩`. -/
def rowQMultBody (A : PTm 2) : PTm 2 :=
  qMultinomial A (fstT (var 1)) (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1))))

/-- `∏_{i < r} qMultinomial A Q c ⟨i, x⟩`. -/
def prodRowQMultinomial (A : PTm 2) (Q r c x : PTm n) : PTm n :=
  ap2 (prodF (rowQMultBody A)) r (pairT Q (pairT c x))

/-- `∏_{j < c} qMultinomial (transposeCell A) Q r ⟨j, x⟩`. -/
def prodColQMultinomial (A : PTm 2) (Q r c x : PTm n) : PTm n :=
  prodRowQMultinomial (transposeCell A) Q c r x

ipra_subst prodRowQMultinomial [subst_ap2, subst_pairT]
ipra_subst prodColQMultinomial [subst_prodRowQMultinomial]

theorem rowQMultBody_at (A : PTm 2) (Q c x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowQMultBody A) i (pairT Q (pairT c x)) ≐
      qMultinomial A Q c (pairT i x) := by
  ipra_eval [rowQMultBody, qMultinomial, subst_ap2, subst_pairT]

/-- Two-flag stabilizer order:
`Q^{rowUpperArea + colUpperArea + domUpperArea} · ∏_{i < r} ∏_{j < c} |GL_{a_{i,j}}(𝔽_Q)|`. -/
def twoFlagStabOrder (A : PTm 2) (Q r c x : PTm n) : PTm n :=
  pw Q (rowUpperArea A r c x + colUpperArea A r c x + domUpperArea A r c x) *
    cellProdGLOrder A Q r c x

ipra_subst twoFlagStabOrder
  [PTm.subst_mul, PTm.subst_add, pw, subst_ap2,
   subst_rowUpperArea, subst_colUpperArea, subst_domUpperArea, subst_cellProdGLOrder]

private theorem compProdGLOrder_congr_bounded (f g : PTm 2) (Q s x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] compProdGLOrder f Q s x ≐ compProdGLOrder g Q s y := by
  unfold compProdGLOrder
  refine prod_congr_bounded (ParabolicFlags.compGLBody f) (ParabolicFlags.compGLBody g)
    (pairT Q x) (pairT Q y) s ?_
  ipra_enter [hj] using [subst_inst2, subst_pairT]
  ipra_scope j sh Δ shifting [Q, s, x, y]
  exact (ParabolicFlags.compGLBody_at f Q' x' j).eqTrans
    ((glOrder_congr (.eqRefl Q') (h.allOpen.wk.impE hj)).eqTrans
      (ParabolicFlags.compGLBody_at g Q' y' j).eqSymm)

/-- Body for `j ↦ glOrder Q (cellVal A i j x)` packed with `⟨Q, ⟨i, x⟩⟩`. -/
private def cellGLFactor (A : PTm 2) : PTm 2 :=
  glOrder (fstT (var 1)) (cellVal A (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1))))

private theorem cellGLFactor_at (A : PTm 2) (Q i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (cellGLFactor A) j (pairT Q (pairT i x)) ≐ glOrder Q (cellVal A i j x) := by
  ipra_eval [cellGLFactor, ParabolicFlags.subst_glOrder, subst_cellVal]

/-- 8. Product Fubini: `cellProdGLOrder (transposeCell A) Q c r x ≐ cellProdGLOrder A Q r c x`. -/
theorem cellProdGLOrder_transpose (A : PTm 2) (Q r c x : PTm n) :
    Γ ⊢[PRAAx] cellProdGLOrder (transposeCell A) Q c r x ≐ cellProdGLOrder A Q r c x := by
  unfold cellProdGLOrder
  ipra_induct r using [subst_ap2, subst_pairT]
  · have hL : Γ ⊢[PRAAx] ap2 (prodF (rowProdGLBody (transposeCell A))) c (pairT Q (pairT zero x)) ≐ one := by
      refine SumTactics.prod_one_of_bounded _ _ c ?_
      ipra_enter [hj] using [subst_inst2, subst_pairT]
      ipra_scope j sh Δ shifting [Q, x]
      exact (rowProdGLBody_at (transposeCell A) Q' zero x' j).eqTrans
        (prod_zero (ParabolicFlags.compGLBody (transposeCell A)) (pairT Q' (pairT j x')))
    have hR : Γ ⊢[PRAAx] ap2 (prodF (rowProdGLBody A)) zero (pairT Q (pairT c x)) ≐ one :=
      prod_zero _ _
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] using [subst_ap2, subst_pairT]
    ipra_scope i sh Δ shifting [Q, c, x]
    have hR : Δ ⊢[PRAAx]
        ap2 (prodF (rowProdGLBody A)) (succ i) (pairT Q' (pairT c' x')) ≐
        ap2 (prodF (rowProdGLBody A)) i (pairT Q' (pairT c' x')) *
          compProdGLOrder A Q' c' (pairT i x') :=
      (prod_succ (rowProdGLBody A) i (pairT Q' (pairT c' x'))).eqTrans
        (congrMul (.eqRefl _) (rowProdGLBody_at A Q' c' x' i))
    have hrow : Δ ⊢[PRAAx]
        compProdGLOrder A Q' c' (pairT i x') ≐
        ap2 (prodF (cellGLFactor A)) c' (pairT Q' (pairT i x')) := by
      unfold compProdGLOrder
      refine prod_congr_bounded (ParabolicFlags.compGLBody A) (cellGLFactor A)
        (pairT Q' (pairT i x')) (pairT Q' (pairT i x')) c' ?_
      ipra_enter [hj] using [subst_inst2, subst_pairT]
      ipra_scope j sh₂ Δ₂ shifting [Q', i, x']
      exact (ParabolicFlags.compGLBody_at A Q'' (pairT i' x'') j).eqTrans
        (cellGLFactor_at A Q'' i' x'' j).eqSymm
    have hL : Δ ⊢[PRAAx]
        ap2 (prodF (rowProdGLBody (transposeCell A))) c' (pairT Q' (pairT (succ i) x')) ≐
        ap2 (prodF (rowProdGLBody (transposeCell A))) c' (pairT Q' (pairT i x')) *
          ap2 (prodF (cellGLFactor A)) c' (pairT Q' (pairT i x')) := by
      have hmul : ∀ (m : PTm _),
          Δ ⊢[PRAAx]
            ap2 (prodF (rowProdGLBody (transposeCell A))) m (pairT Q' (pairT (succ i) x')) ≐
            ap2 (prodF (rowProdGLBody (transposeCell A))) m (pairT Q' (pairT i x')) *
              ap2 (prodF (cellGLFactor A)) m (pairT Q' (pairT i x')) := by
        intro m
        ipra_induct m using [subst_ap2, subst_pairT, PTm.subst_mul]
        · exact (prod_zero _ _).eqTrans
            ((congrMul (prod_zero _ _) (prod_zero _ _)).eqTrans (one_mul one)).eqSymm
        · ipra_step [ih2] using [subst_ap2, subst_pairT, PTm.subst_mul]
          ipra_scope j sh₂ Δ₂ shifting [Q', i, x']
          have h1 := rowProdGLBody_at (Γ := Δ₂) (transposeCell A) Q'' (succ i') x'' j
          have h2 : Δ₂ ⊢[PRAAx] compProdGLOrder (transposeCell A) Q'' (succ i') (pairT j x'') ≐
              compProdGLOrder (transposeCell A) Q'' i' (pairT j x'') *
                glOrder Q'' (cellVal A i' j x'') :=
            (prod_succ (ParabolicFlags.compGLBody (transposeCell A)) i' (pairT Q'' (pairT j x''))).eqTrans
              (congrMul (.eqRefl _)
                ((ParabolicFlags.compGLBody_at (transposeCell A) Q'' (pairT j x'') i').eqTrans
                  (glOrder_congr (.eqRefl Q'') (transposeCell_at A i' j x''))))
          have h3 := (rowProdGLBody_at (Γ := Δ₂) (transposeCell A) Q'' i' x'' j).eqSymm
          have h4 := (cellGLFactor_at (Γ := Δ₂) A Q'' i' x'' j).eqSymm
          have hLm := (prod_succ (Γ := Δ₂) (rowProdGLBody (transposeCell A)) j
            (pairT Q'' (pairT (succ i') x''))).eqTrans
            (congrMul ih2 (h1.eqTrans (h2.eqTrans (congrMul h3 h4))))
          have hRm := congrMul
            (prod_succ (Γ := Δ₂) (rowProdGLBody (transposeCell A)) j (pairT Q'' (pairT i' x'')))
            (prod_succ (Γ := Δ₂) (cellGLFactor A) j (pairT Q'' (pairT i' x'')))
          refine hLm.eqTrans (.eqTrans ?_ hRm.eqSymm)
          dsimp only [j, Q'', i', x'', sh₂, sh, Syn.shift, inst2]
          ipra_ring
      exact hmul c'
    exact hL.eqTrans ((congrMul ih hrow.eqSymm).eqTrans hR.eqSymm)

/-- 9. Transpose symmetry of the two-flag stabilizer order. -/
theorem twoFlagStabOrder_transpose (A : PTm 2) (Q r c x : PTm n) :
    Γ ⊢[PRAAx] twoFlagStabOrder (transposeCell A) Q c r x ≐ twoFlagStabOrder A Q r c x := by
  unfold twoFlagStabOrder
  have hexp : Γ ⊢[PRAAx]
      rowUpperArea (transposeCell A) c r x + colUpperArea (transposeCell A) c r x +
        domUpperArea (transposeCell A) c r x ≐
      rowUpperArea A r c x + colUpperArea A r c x + domUpperArea A r c x :=
    (congrAdd (congrAdd (rowUpperArea_transpose A r c x) (colUpperArea_transpose A r c x))
      (domUpperArea_transpose A r c x)).eqTrans (by ipra_ring)
  exact congrMul (congrAp2 powF hexp (.eqRefl Q)) (cellProdGLOrder_transpose A Q r c x)

/-- 10. Product of row `GL` orders split across cells (for `1 ≤ Q`). -/
theorem compProdGLOrder_rows_split (A : PTm 2) {Q : PTm n} (r c x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] compProdGLOrder (rowSumBody A) Q r (pairT c x) ≐
      pw Q (rowUpperArea A r c x) * cellProdGLOrder A Q r c x * prodRowQMultinomial A Q r c x := by
  unfold compProdGLOrder rowUpperArea cellProdGLOrder prodRowQMultinomial
  ipra_induct r using [subst_ap2, subst_pairT, pw, PTm.subst_mul]
  · have hL := prod_zero (Γ := Γ) (ParabolicFlags.compGLBody (rowSumBody A)) (pairT Q (pairT c x))
    have hR := (congrMul (congrMul
        ((congrAp2 powF (sum_zero (Γ := Γ) (rowUpperBody A) (pairT c x)) (.eqRefl Q)).eqTrans (pw_zero Q))
        (prod_zero (Γ := Γ) (rowProdGLBody A) (pairT Q (pairT c x))))
        (prod_zero (Γ := Γ) (rowQMultBody A) (pairT Q (pairT c x)))).eqTrans
      ((congrMul (one_mul one) (.eqRefl one)).eqTrans (one_mul one))
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] with [hQ] using [subst_ap2, subst_pairT, pw, PTm.subst_mul]
    ipra_scope i sh Δ shifting [Q, c, x]
    have hpar := glOrder_parabolic (Γ := Δ) A c' (pairT i x') hQ
    have hstepL := (prod_succ (Γ := Δ) (ParabolicFlags.compGLBody (rowSumBody A)) i
      (pairT Q' (pairT c' x'))).eqTrans
      (congrMul ih ((ParabolicFlags.compGLBody_at (rowSumBody A) Q' (pairT c' x') i).eqTrans
        ((glOrder_congr (.eqRefl Q') (rowSumBody_at A i c' x')).eqTrans hpar)))
    have hA := (congrAp2 powF ((sum_succ (Γ := Δ) (rowUpperBody A) i (pairT c' x')).eqTrans
        (congrAdd (.eqRefl _) (rowUpperBody_at A i c' x'))) (.eqRefl Q')).eqTrans
      (pw_add Q' _ _)
    have hG := (prod_succ (Γ := Δ) (rowProdGLBody A) i (pairT Q' (pairT c' x'))).eqTrans
      (congrMul (.eqRefl _) (rowProdGLBody_at A Q' c' x' i))
    have hM := (prod_succ (Γ := Δ) (rowQMultBody A) i (pairT Q' (pairT c' x'))).eqTrans
      (congrMul (.eqRefl _) (rowQMultBody_at A Q' c' x' i))
    refine hstepL.eqTrans (.eqTrans ?_ (congrMul (congrMul hA hG) hM).eqSymm)
    dsimp only [parabolicStabOrder, upperArea, upperAreaStep, rowOffDiag, vecOffDiag, vecOffDiagBody, vecSum, i, Q', c', x', sh, Syn.shift]
    ipra_ring

/-- 11. Row-parabolic stabilizer factored through `twoFlagStabOrder` (for `1 ≤ Q`). -/
theorem parabolicStab_twoFlag_row (A : PTm 2) {Q : PTm n} (r c x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] parabolicStabOrder (rowSumBody A) Q r (pairT c x) ≐
      twoFlagStabOrder A Q r c x *
        (pw Q (invUpperArea A r c x) * prodRowQMultinomial A Q r c x) := by
  unfold parabolicStabOrder twoFlagStabOrder
  have h1 := congrAp2 powF (upperArea_rowSums_decomp (Γ := Γ) A r c x) (.eqRefl Q)
  have h2 := compProdGLOrder_rows_split A r c x hQ
  have hL := congrMul h1 h2
  have hpw : Γ ⊢[PRAAx]
      pw Q (colUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x) *
        pw Q (rowUpperArea A r c x) ≐
      pw Q (rowUpperArea A r c x + colUpperArea A r c x + domUpperArea A r c x) *
        pw Q (invUpperArea A r c x) :=
    (pw_add Q _ _).eqSymm.eqTrans
      ((congrAp2 powF (by ipra_ring) (.eqRefl Q)).eqTrans (pw_add Q _ _))
  have hrearr : Γ ⊢[PRAAx]
      pw Q (colUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x) *
        (pw Q (rowUpperArea A r c x) * cellProdGLOrder A Q r c x * prodRowQMultinomial A Q r c x) ≐
      (pw Q (colUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x) *
        pw Q (rowUpperArea A r c x)) *
        (cellProdGLOrder A Q r c x * prodRowQMultinomial A Q r c x) := by ipra_ring
  exact hL.eqTrans (hrearr.eqTrans ((congrMul hpw (.eqRefl _)).eqTrans (by ipra_ring)))

/-- 12. Full `GL` order factored along the row-parabolic two-flag orbit (for `1 ≤ Q`). -/
theorem glOrder_twoFlag_row (A : PTm 2) {Q : PTm n} (r c x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] glOrder Q (totalByRows A r c x) ≐
      twoFlagStabOrder A Q r c x *
        (pw Q (invUpperArea A r c x) *
          qMultinomial (rowSumBody A) Q r (pairT c x) *
          prodRowQMultinomial A Q r c x) := by
  have h1 := glOrder_parabolic (Γ := Γ) (rowSumBody A) r (pairT c x) hQ
  have h2 := parabolicStab_twoFlag_row A r c x hQ
  refine h1.eqTrans ((congrMul h2 (.eqRefl _)).eqTrans ?_)
  ipra_ring

/-- 13. Column-parabolic stabilizer factored through `twoFlagStabOrder` (for `1 ≤ Q`). -/
theorem parabolicStab_twoFlag_col (A : PTm 2) {Q : PTm n} (r c x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] parabolicStabOrder (colSumBody A) Q c (pairT r x) ≐
      twoFlagStabOrder A Q r c x *
        (pw Q (invUpperArea A r c x) * prodColQMultinomial A Q r c x) := by
  unfold parabolicStabOrder twoFlagStabOrder
  have h1 := congrAp2 powF (upperArea_colSums_decomp (Γ := Γ) A r c x) (.eqRefl Q)
  have hcol_gl : Γ ⊢[PRAAx] compProdGLOrder (colSumBody A) Q c (pairT r x) ≐
      compProdGLOrder (rowSumBody (transposeCell A)) Q c (pairT r x) := by
    refine compProdGLOrder_congr_bounded (colSumBody A) (rowSumBody (transposeCell A))
      Q c (pairT r x) (pairT r x) ?_
    ipra_enter [hj] using [subst_inst2, subst_pairT]
    ipra_scope j sh Δ shifting [r, x]
    exact (colSumBody_at A j r' x').eqTrans
      (rowSumBody_at (transposeCell A) j r' x').eqSymm
  have h2 := hcol_gl.eqTrans
    ((compProdGLOrder_rows_split (transposeCell A) c r x hQ).eqTrans
      (congrMul (congrMul
        (congrAp2 powF (rowUpperArea_transpose A r c x) (.eqRefl Q))
        (cellProdGLOrder_transpose A Q r c x))
        (.eqRefl _)))
  have hpw : Γ ⊢[PRAAx]
      pw Q (rowUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x) *
        pw Q (colUpperArea A r c x) ≐
      pw Q (rowUpperArea A r c x + colUpperArea A r c x + domUpperArea A r c x) *
        pw Q (invUpperArea A r c x) :=
    (pw_add Q _ _).eqSymm.eqTrans
      ((congrAp2 powF (by ipra_ring) (.eqRefl Q)).eqTrans (pw_add Q _ _))
  have hrearr : Γ ⊢[PRAAx]
      pw Q (rowUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x) *
        (pw Q (colUpperArea A r c x) * cellProdGLOrder A Q r c x * prodColQMultinomial A Q r c x) ≐
      (pw Q (rowUpperArea A r c x + domUpperArea A r c x + invUpperArea A r c x) *
        pw Q (colUpperArea A r c x)) *
        (cellProdGLOrder A Q r c x * prodColQMultinomial A Q r c x) := by ipra_ring
  exact (congrMul h1 h2).eqTrans (hrearr.eqTrans ((congrMul hpw (.eqRefl _)).eqTrans (by ipra_ring)))

/-- 14. Full `GL` order factored along the column-parabolic two-flag orbit (for `1 ≤ Q`). -/
theorem glOrder_twoFlag_col (A : PTm 2) {Q : PTm n} (r c x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] glOrder Q (totalByCols A r c x) ≐
      twoFlagStabOrder A Q r c x *
        (pw Q (invUpperArea A r c x) *
          qMultinomial (colSumBody A) Q c (pairT r x) *
          prodColQMultinomial A Q r c x) := by
  have h1 := glOrder_parabolic (Γ := Γ) (colSumBody A) c (pairT r x) hQ
  have h2 := parabolicStab_twoFlag_col A r c x hQ
  refine h1.eqTrans ((congrMul h2 (.eqRefl _)).eqTrans ?_)
  ipra_ring

/-- Positivity of `staircase Q m` for `1 ≤ Q`. -/
theorem staircase_pos {Q : PTm n} (hQ : Γ ⊢[PRAAx] le one Q) (m : PTm n) :
    Γ ⊢[PRAAx] le one (staircase Q m) := by
  refine prod_one_le_bounded powers Q m ?_
  ipra_enter [hj] with [hQ] using [subst_inst2]
  ipra_scope j sh Δ shifting [Q]
  have hp : Δ ⊢[PRAAx] inst2 powers j Q' ≐ pw Q' j := by ipra_eval [powers, pw]
  exact le_congr (.eqRefl one) hp.eqSymm (pw_one_le_local hQ j)

/-- 15. Positivity of `glOrder Q m` for `2 ≤ Q`. -/
theorem glOrder_pos {Q : PTm n} (hQ : Γ ⊢[PRAAx] le two Q) (m : PTm n) :
    Γ ⊢[PRAAx] le one (glOrder Q m) :=
  Common.one_le_mul _ _ (staircase_pos (le_trans Common.one_le_two hQ) m) (qFactorial_pos hQ m)

/-- Positivity of `cellProdGLOrder A Q r c x` for `2 ≤ Q`. -/
theorem cellProdGLOrder_pos (A : PTm 2) {Q : PTm n} (r c x : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] le one (cellProdGLOrder A Q r c x) := by
  refine prod_one_le_bounded (rowProdGLBody A) (pairT Q (pairT c x)) r ?_
  ipra_enter [hi] with [hQ] using [subst_inst2, subst_pairT]
  ipra_scope i sh Δ shifting [Q, c, x]
  refine le_congr (.eqRefl one) (rowProdGLBody_at A Q' c' x' i).eqSymm ?_
  refine prod_one_le_bounded (ParabolicFlags.compGLBody A) (pairT Q' (pairT i x')) c' ?_
  ipra_enter [hj] with [hQ] using [subst_inst2, subst_pairT]
  ipra_scope j sh₂ Δ₂ shifting [Q', i, x']
  exact le_congr (.eqRefl one) (ParabolicFlags.compGLBody_at A Q'' (pairT i' x'') j).eqSymm
    (glOrder_pos hQ _)

/-- 16. Positivity of `twoFlagStabOrder A Q r c x` for `2 ≤ Q`. -/
theorem twoFlagStabOrder_pos (A : PTm 2) {Q : PTm n} (r c x : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] le one (twoFlagStabOrder A Q r c x) :=
  Common.one_le_mul _ _
    (pw_one_le_local (le_trans Common.one_le_two hQ) _)
    (cellProdGLOrder_pos A r c x hQ)

/-- 17. **Bruhat two-flag `Q`-multinomial symmetry** (for `2 ≤ Q`):
`qMultinomial (rowSumBody A) Q r ⟨c, x⟩ * prodRowQMultinomial A Q r c x ≐
 qMultinomial (colSumBody A) Q c ⟨r, x⟩ * prodColQMultinomial A Q r c x`. -/
theorem twoFlag_qMultinomial_symmetry (A : PTm 2) {Q : PTm n} (r c x : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx]
      qMultinomial (rowSumBody A) Q r (pairT c x) * prodRowQMultinomial A Q r c x ≐
      qMultinomial (colSumBody A) Q c (pairT r x) * prodColQMultinomial A Q r c x := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans Common.one_le_two hQ
  have heq_gl : Γ ⊢[PRAAx] glOrder Q (totalByRows A r c x) ≐ glOrder Q (totalByCols A r c x) :=
    glOrder_congr (.eqRefl Q) (contingency_fubini A r c x)
  have hL := (glOrder_twoFlag_row A r c x hQ1).eqSymm.eqTrans
    (heq_gl.eqTrans (glOrder_twoFlag_col A r c x hQ1))
  have hfac_pos : Γ ⊢[PRAAx] le one (twoFlagStabOrder A Q r c x * pw Q (invUpperArea A r c x)) :=
    Common.one_le_mul _ _ (twoFlagStabOrder_pos A r c x hQ) (pw_one_le_local hQ1 _)
  have hrearr : Γ ⊢[PRAAx]
      (twoFlagStabOrder A Q r c x * pw Q (invUpperArea A r c x)) *
        (qMultinomial (rowSumBody A) Q r (pairT c x) * prodRowQMultinomial A Q r c x) ≐
      (twoFlagStabOrder A Q r c x * pw Q (invUpperArea A r c x)) *
        (qMultinomial (colSumBody A) Q c (pairT r x) * prodColQMultinomial A Q r c x) := by
    refine .eqTrans (by ipra_ring) (hL.eqTrans (by ipra_ring))
  exact Common.mul_cancel_eq (Common.pos_of_one_le hfac_pos) hrearr

end StabilizerFactorization

-- ============================================================================
-- Section 3: Unsplit (matching) specialization and diagonal stabilizer
-- ============================================================================

section UnsplitAndDiagonal

private def otherZero (v : PTm 2) {m : ℕ} (c j₀ z : PTm m) : Fm PTm m :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶ neg (var 0 ≐ Syn.shift j₀) ⟶
    inst2 v (var 0) (Syn.shift z) ≐ zero)

private theorem subst_otherZero {m k : ℕ} (σ : Fin m → PTm k) (v : PTm 2) (c j₀ z : PTm m) :
    (otherZero v c j₀ z).subst σ =
      otherZero v (Syn.subst σ c) (Syn.subst σ j₀) (Syn.subst σ z) := by
  simp only [otherZero, Fm.subst_all, Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq,
    subst_lt, subst_inst2, PTm.subst_zero, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem otherZero_at {m : ℕ} {Δ : List (Fm PTm m)} {v : PTm 2} {c j₀ z l : PTm m}
    (h : Δ ⊢[PRAAx] otherZero v c j₀ z) (hl : Δ ⊢[PRAAx] lt l c)
    (hne : Δ ⊢[PRAAx] neg (l ≐ j₀)) :
    Δ ⊢[PRAAx] inst2 v l z ≐ zero := by
  have ha : Δ ⊢[PRAAx] lt l c ⟶ neg (l ≐ j₀) ⟶ inst2 v l z ≐ zero := by
    simpa only [otherZero, Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_inst2,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE l
  exact (ha.impE hl).impE hne

/-- 18. Every unsplit 1D vector has trivial `Q`-multinomial `qMultinomial v Q c z ≐ 1` (`2 ≤ Q`). -/
theorem qMultinomial_eq_one_of_unsplit (v : PTm 2) {Q c z : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hpos : Γ ⊢[PRAAx] le one (vecSum v c z))
    (hunsplit : Γ ⊢[PRAAx] vecOffDiag v c z ≐ zero) :
    Γ ⊢[PRAAx] qMultinomial v Q c z ≐ one := by
  have hu := unique_nonempty_cell_of_unsplit v hpos hunsplit
  let j₀ := ParabolicFlags.firstNonemptyCell v c z
  have hj₀_lt : Γ ⊢[PRAAx] lt j₀ c := hu.andE₁
  have hother : Γ ⊢[PRAAx] otherZero v c j₀ z := hu.andE₂.andE₂
  unfold qMultinomial
  refine SumTactics.prod_one_of_bounded (qMultinomialBody v) (pairT Q z) c ?_
  ipra_enter [hj] with [hQ, hj₀_lt, hother] using [subst_inst2, subst_pairT, subst_otherZero]
  ipra_scope j sh Δ shifting [Q, c, z, j₀]
  refine (qMultinomialBody_at v Q' z' j).eqTrans ?_
  ipra_cases (eq_or_ne j j₀') as [heq, hne] with [hQ, hj₀_lt, hother, hj]
  · have hpref0 : (j ≐ j₀') :: Δ ⊢[PRAAx] compSum v j z' ≐ zero := by
      unfold compSum
      refine (SumTactics.sum_const_of v j zero z' ?_).eqTrans (mul_zero j)
      ipra_enter [hl] with [hj, hother, heq] using [subst_inst2, subst_otherZero]
      ipra_scope l sh₂ Δ₂ shifting [j, c', z', j₀']
      have hlc : Δ₂ ⊢[PRAAx] lt l c'' := lt_of_lt_of_le hl (le_of_lt hj)
      have hne_l : Δ₂ ⊢[PRAAx] neg (l ≐ j₀'') := by
        refine .impI ?_
        have hbad : _ ⊢[PRAAx] lt l l := lt_congr (.eqRefl l) (heq.wk.eqTrans Prf.hyp0.eqSymm) hl.wk
        exact lt_irrefl l .bot hbad
      exact otherZero_at hother hlc hne_l
    have hsucc : _ ⊢[PRAAx] compSum v (succ j) z' ≐ inst2 v j z' :=
      (sum_succ v j z').eqTrans ((congrAdd hpref0 (.eqRefl _)).eqTrans (zero_add _))
    exact (qBinom_congr_local hsucc (.eqRefl _)).eqTrans (qBinom_self hQ _)
  · have hv0 : _ ⊢[PRAAx] inst2 v j z' ≐ zero := otherZero_at hother hj hne
    exact (qBinom_congr_local (.eqRefl _) hv0).eqTrans (qBinom_zero_right hQ _)

/-- 19. Every unsplit 1D vector collapses its product of cell `GL` orders to `glOrder Q (vecSum v c z)`. -/
theorem compProdGLOrder_eq_of_unsplit (v : PTm 2) {Q c z : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hpos : Γ ⊢[PRAAx] le one (vecSum v c z))
    (hunsplit : Γ ⊢[PRAAx] vecOffDiag v c z ≐ zero) :
    Γ ⊢[PRAAx] compProdGLOrder v Q c z ≐ glOrder Q (vecSum v c z) := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans Common.one_le_two hQ
  have hpar := glOrder_parabolic (Γ := Γ) v c z hQ1
  have hq1 := qMultinomial_eq_one_of_unsplit v hQ hpos hunsplit
  have hpw1 : Γ ⊢[PRAAx] pw Q (upperArea v c z) ≐ one :=
    (congrAp2 powF hunsplit (.eqRefl Q)).eqTrans (pw_zero Q)
  unfold parabolicStabOrder at hpar
  have hsimp : Γ ⊢[PRAAx] glOrder Q (vecSum v c z) ≐ compProdGLOrder v Q c z :=
    hpar.eqTrans ((congrMul (congrMul hpw1 (.eqRefl _)) hq1).eqTrans
      ((congrMul (one_mul _) (.eqRefl one)).eqTrans (Common.mul_one_right _)))
  exact hsimp.eqSymm

/-- 20. For unsplit rows and columns, both `rowUpperArea` and `colUpperArea` vanish. -/
theorem rowUpperArea_of_unsplit (A : PTm 2) {r c x : PTm n}
    (hR : Γ ⊢[PRAAx] unsplitRows A r c x)
    (hC : Γ ⊢[PRAAx] unsplitCols A r c x) :
    Γ ⊢[PRAAx] (rowUpperArea A r c x ≐ zero) ⋏ (colUpperArea A r c x ≐ zero) := by
  refine .andI ?_ ?_
  · unfold rowUpperArea
    refine (SumTactics.sum_const_of (rowUpperBody A) r zero (pairT c x) ?_).eqTrans (mul_zero r)
    ipra_enter [hi] with [hR] using [subst_inst2, subst_pairT]
    ipra_scope i sh Δ shifting [r, c, x]
    exact (rowUpperBody_at A i c' x').eqTrans (unsplitRows_at A hR hi).andE₂
  · unfold colUpperArea
    refine (SumTactics.sum_const_of (colUpperBody A) c zero (pairT r x) ?_).eqTrans (mul_zero c)
    ipra_enter [hj] with [hC] using [subst_inst2, subst_pairT]
    ipra_scope j sh Δ shifting [r, c, x]
    exact (colUpperBody_at A j r' x').eqTrans (unsplitCols_at A hC hj).andE₂

/-- 21. For unsplit rows and columns (`2 ≤ Q`), both `prodRowQMultinomial` and
`prodColQMultinomial` equal `one`. -/
theorem prodRowQMultinomial_of_unsplit (A : PTm 2) {Q r c x : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hR : Γ ⊢[PRAAx] unsplitRows A r c x)
    (hC : Γ ⊢[PRAAx] unsplitCols A r c x) :
    Γ ⊢[PRAAx] (prodRowQMultinomial A Q r c x ≐ one) ⋏
      (prodColQMultinomial A Q r c x ≐ one) := by
  refine .andI ?_ ?_
  · unfold prodRowQMultinomial
    refine SumTactics.prod_one_of_bounded (rowQMultBody A) (pairT Q (pairT c x)) r ?_
    ipra_enter [hi] with [hQ, hR] using [subst_inst2, subst_pairT]
    ipra_scope i sh Δ shifting [Q, r, c, x]
    have hri := unsplitRows_at A hR hi
    exact (rowQMultBody_at A Q' c' x' i).eqTrans
      (qMultinomial_eq_one_of_unsplit A hQ hri.andE₁ hri.andE₂)
  · unfold prodColQMultinomial prodRowQMultinomial
    refine SumTactics.prod_one_of_bounded (rowQMultBody (transposeCell A))
      (pairT Q (pairT r x)) c ?_
    ipra_enter [hj] with [hQ, hC] using [subst_inst2, subst_pairT]
    ipra_scope j sh Δ shifting [Q, r, c, x]
    have hcj := unsplitCols_at A hC hj
    exact (rowQMultBody_at (transposeCell A) Q' r' x' j).eqTrans
      (qMultinomial_eq_one_of_unsplit (transposeCell A) hQ hcj.andE₁ hcj.andE₂)

/-- 22. **Unsplit two-flag stabilizer and matching symmetry** (`2 ≤ Q`). -/
theorem twoFlag_unsplit_stabilizer (A : PTm 2) {Q r c x : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hR : Γ ⊢[PRAAx] unsplitRows A r c x)
    (hC : Γ ⊢[PRAAx] unsplitCols A r c x) :
    Γ ⊢[PRAAx]
      (cellProdGLOrder A Q r c x ≐ compProdGLOrder (rowSumBody A) Q r (pairT c x)) ⋏
      (twoFlagStabOrder A Q r c x ≐
        pw Q (domUpperArea A r c x) * compProdGLOrder (rowSumBody A) Q r (pairT c x)) ⋏
      (glOrder Q (totalByRows A r c x) ≐
        twoFlagStabOrder A Q r c x *
          (pw Q (invUpperArea A r c x) * qMultinomial (rowSumBody A) Q r (pairT c x))) ⋏
      (qMultinomial (rowSumBody A) Q r (pairT c x) ≐
        qMultinomial (colSumBody A) Q c (pairT r x)) := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans Common.one_le_two hQ
  have harea := rowUpperArea_of_unsplit A hR hC
  have hmult := prodRowQMultinomial_of_unsplit A hQ hR hC
  have hcell : Γ ⊢[PRAAx] cellProdGLOrder A Q r c x ≐
      compProdGLOrder (rowSumBody A) Q r (pairT c x) := by
    unfold cellProdGLOrder compProdGLOrder
    refine prod_congr_bounded (rowProdGLBody A) (ParabolicFlags.compGLBody (rowSumBody A))
      (pairT Q (pairT c x)) (pairT Q (pairT c x)) r ?_
    ipra_enter [hi] with [hQ, hR] using [subst_inst2, subst_pairT]
    ipra_scope i sh Δ shifting [Q, r, c, x]
    have hri := unsplitRows_at A hR hi
    exact (rowProdGLBody_at A Q' c' x' i).eqTrans
      ((compProdGLOrder_eq_of_unsplit A hQ hri.andE₁ hri.andE₂).eqTrans
        ((glOrder_congr (.eqRefl Q') (rowSumBody_at A i c' x').eqSymm).eqTrans
          (ParabolicFlags.compGLBody_at (rowSumBody A) Q' (pairT c' x') i).eqSymm))
  have hstab : Γ ⊢[PRAAx] twoFlagStabOrder A Q r c x ≐
      pw Q (domUpperArea A r c x) * compProdGLOrder (rowSumBody A) Q r (pairT c x) := by
    unfold twoFlagStabOrder
    have hexp : Γ ⊢[PRAAx]
        rowUpperArea A r c x + colUpperArea A r c x + domUpperArea A r c x ≐
        domUpperArea A r c x :=
      (congrAdd (congrAdd harea.andE₁ harea.andE₂) (.eqRefl _)).eqTrans
        ((congrAdd (add_zero zero) (.eqRefl _)).eqTrans (zero_add _))
    exact congrMul (congrAp2 powF hexp (.eqRefl Q)) hcell
  have hgl : Γ ⊢[PRAAx] glOrder Q (totalByRows A r c x) ≐
      twoFlagStabOrder A Q r c x *
        (pw Q (invUpperArea A r c x) * qMultinomial (rowSumBody A) Q r (pairT c x)) :=
    (glOrder_twoFlag_row A r c x hQ1).eqTrans
      (congrMul (.eqRefl _) ((congrMul (.eqRefl (pw Q (invUpperArea A r c x) * qMultinomial (rowSumBody A) Q r (pairT c x))) hmult.andE₁).eqTrans (Common.mul_one_right _)))
  have hsym : Γ ⊢[PRAAx] qMultinomial (rowSumBody A) Q r (pairT c x) ≐
      qMultinomial (colSumBody A) Q c (pairT r x) := by
    have h := twoFlag_qMultinomial_symmetry A r c x hQ
    have hL := (congrMul (.eqRefl (qMultinomial (rowSumBody A) Q r (pairT c x))) hmult.andE₁).eqTrans (Common.mul_one_right _)
    have hR := (congrMul (.eqRefl (qMultinomial (colSumBody A) Q c (pairT r x))) hmult.andE₂).eqTrans (Common.mul_one_right _)
    exact hL.eqSymm.eqTrans (h.eqTrans hR)
  exact .andI hcell (.andI hstab (.andI hgl hsym))

private def diagProp (A : PTm 2) {m : ℕ} (r x : PTm m) : Fm PTm m :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
      neg (var 1 ≐ var 0) ⟶
      cellVal A (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero))

private theorem subst_diagProp {m k : ℕ} (σ : Fin m → PTm k) (A : PTm 2) (r x : PTm m) :
    (diagProp A r x).subst σ = diagProp A (Syn.subst σ r) (Syn.subst σ x) := by
  have hup1 : Syn.up (Syn.up σ) 1 = var 1 := by simp [Syn.up, Syn.shift]
  simp only [diagProp, Fm.subst_all, Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq,
    subst_lt, subst_cellVal, PTm.subst_zero, Syn.subst_var, Syn.up_zero, hup1, Syn.subst_up_shift]

/-- 23. **Diagonal identity stabilizer** (`1 ≤ Q`):
if `cellVal A i j x ≐ zero` for all distinct `i, j < r`, then `rowUpperArea`, `colUpperArea`,
and `invUpperArea` vanish, `domUpperArea` equals `upperArea (rowSumBody A) r ⟨r, x⟩`, and
`twoFlagStabOrder A Q r r x ≐ parabolicStabOrder (rowSumBody A) Q r ⟨r, x⟩`. -/
theorem twoFlag_diagonal_stabilizer (A : PTm 2) {Q r x : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiag : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
        neg (var 1 ≐ var 0) ⟶
        cellVal A (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero))) :
    Γ ⊢[PRAAx]
      (rowUpperArea A r r x ≐ zero) ⋏
      (colUpperArea A r r x ≐ zero) ⋏
      (invUpperArea A r r x ≐ zero) ⋏
      (domUpperArea A r r x ≐ upperArea (rowSumBody A) r (pairT r x)) ⋏
      (twoFlagStabOrder A Q r r x ≐ parabolicStabOrder (rowSumBody A) Q r (pairT r x)) := by
  let _ := hQ
  change Γ ⊢[PRAAx] diagProp A r x at hdiag
  have hdiag_at {m : ℕ} {Δ : List (Fm PTm m)} {i j r' x' : PTm m}
      (hd : Δ ⊢[PRAAx] diagProp A r' x')
      (hi : Δ ⊢[PRAAx] lt i r') (hj : Δ ⊢[PRAAx] lt j r') (hne : Δ ⊢[PRAAx] neg (i ≐ j)) :
      Δ ⊢[PRAAx] cellVal A i j x' ≐ zero := by
    have h1 : Δ ⊢[PRAAx] lt i r' ⟶ Fm.all (lt (var 0) (Syn.shift r') ⟶
        neg (Syn.shift i ≐ var 0) ⟶ cellVal A (Syn.shift i) (var 0) (Syn.shift x') ≐ zero) := by
      have h0 := hd.allE i
      have hup0 : Syn.up (Syn.inst i) 0 = var 0 := rfl
      have hup1 : Syn.up (Syn.inst i) 1 = Syn.shift i := by simp [Syn.up, Syn.inst, Syn.shift]
      simpa only [diagProp, Fm.subst_imp, Fm.subst_all, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.shift_subst,
        Syn.subst_up_shift, PTm.subst_zero, hup0, hup1] using h0
    have h2 := h1.impE hi
    have h3 : Δ ⊢[PRAAx] lt j r' ⟶ neg (i ≐ j) ⟶ cellVal A i j x' ≐ zero := by
      simpa only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_cellVal,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero] using h2.allE j
    exact (h3.impE hj).impE hne
  have hrow0 : Γ ⊢[PRAAx] rowUpperArea A r r x ≐ zero := by
    unfold rowUpperArea
    refine (SumTactics.sum_const_of (rowUpperBody A) r zero (pairT r x) ?_).eqTrans (mul_zero r)
    ipra_enter [hi] with [hdiag] using [subst_inst2, subst_pairT, subst_diagProp]
    ipra_scope i sh Δ shifting [r, x]
    refine (rowUpperBody_at A i r' x').eqTrans ?_
    unfold rowOffDiag vecOffDiag
    refine (SumTactics.sum_const_of (vecOffDiagBody A) r' zero (pairT i x') ?_).eqTrans (mul_zero r')
    ipra_enter [hj] with [hdiag, hi] using [subst_inst2, subst_pairT, subst_diagProp]
    ipra_scope j sh₂ Δ₂ shifting [i, r', x']
    refine (vecOffDiagBody_at A j (pairT i' x'')).eqTrans ?_
    ipra_cases (eq_or_ne i' j) as [heq, hne] with [hdiag, hi, hj]
    · have hsum0 : ((i' ≐ j) :: Δ₂) ⊢[PRAAx] vecSum A j (pairT i' x'') ≐ zero := by
        unfold vecSum
        refine (SumTactics.sum_const_of A j zero (pairT i' x'') ?_).eqTrans (mul_zero j)
        ipra_enter [hl] with [hdiag, hi, hj, heq] using [subst_inst2, subst_pairT, subst_diagProp]
        ipra_scope l sh₃ Δ₃ shifting [j, i', r'', x'']
        have hne_l : Δ₃ ⊢[PRAAx] neg (i'' ≐ l) := .impI (lt_irrefl l .bot
          (lt_congr (.eqRefl l) (heq.wk.eqSymm.eqTrans Prf.hyp0) hl.wk))
        exact hdiag_at hdiag hi (lt_of_lt_of_le hl (le_of_lt hj)) hne_l
      exact (congrMul hsum0 (.eqRefl _)).eqTrans (zero_mul _)
    · have hz : (neg (i' ≐ j) :: Δ₂) ⊢[PRAAx] cellVal A i' j x'' ≐ zero :=
        hdiag_at hdiag hi hj hne
      exact (congrMul (.eqRefl _) hz).eqTrans (mul_zero _)
  have hcol0 : Γ ⊢[PRAAx] colUpperArea A r r x ≐ zero := by
    unfold colUpperArea
    refine (SumTactics.sum_const_of (colUpperBody A) r zero (pairT r x) ?_).eqTrans (mul_zero r)
    ipra_enter [hj] with [hdiag] using [subst_inst2, subst_pairT, subst_diagProp]
    ipra_scope j sh Δ shifting [r, x]
    refine (colUpperBody_at A j r' x').eqTrans ?_
    unfold colOffDiag vecOffDiag
    refine (SumTactics.sum_const_of (vecOffDiagBody (transposeCell A)) r' zero (pairT j x') ?_).eqTrans (mul_zero r')
    ipra_enter [hi] with [hdiag, hj] using [subst_inst2, subst_pairT, subst_diagProp]
    ipra_scope i sh₂ Δ₂ shifting [j, r', x']
    refine (vecOffDiagBody_at (transposeCell A) i (pairT j' x'')).eqTrans ?_
    ipra_cases (eq_or_ne i j') as [heq, hne] with [hdiag, hj, hi]
    · have hsum0 : ((i ≐ j') :: Δ₂) ⊢[PRAAx] vecSum (transposeCell A) i (pairT j' x'') ≐ zero := by
        unfold vecSum
        refine (SumTactics.sum_const_of (transposeCell A) i zero (pairT j' x'') ?_).eqTrans (mul_zero i)
        ipra_enter [hl] with [hdiag, hj, hi, heq] using [subst_inst2, subst_pairT, subst_diagProp]
        ipra_scope l sh₃ Δ₃ shifting [i, j', r'', x'']
        have hne_l : Δ₃ ⊢[PRAAx] neg (l ≐ j'') := .impI (lt_irrefl l .bot
          (lt_congr (.eqRefl l) (heq.wk.eqTrans Prf.hyp0.eqSymm) hl.wk))
        exact (transposeCell_at A l j'' x''').eqTrans
          (hdiag_at hdiag (lt_of_lt_of_le hl (le_of_lt hi)) hj hne_l)
      exact (congrMul hsum0 (.eqRefl _)).eqTrans (zero_mul _)
    · have hz := (transposeCell_at A i j' x'').eqTrans (hdiag_at (r' := r'') (x' := x'') hdiag hi hj hne)
      exact (congrMul (.eqRefl _) hz).eqTrans (mul_zero _)
  have hinv0 : Γ ⊢[PRAAx] invUpperArea A r r x ≐ zero := by
    unfold invUpperArea
    refine (SumTactics.sum_const_of (oB (invCellBody A)) r zero (pairT r x) ?_).eqTrans (mul_zero r)
    ipra_enter [hi] with [hdiag] using [subst_inst2, subst_pairT, subst_diagProp]
    ipra_scope i sh Δ shifting [r, x]
    refine (oB_at (invCellBody A) i r' x').eqTrans ?_
    refine (SumTactics.sum_const_of (rowB (invCellBody A)) r' zero (pairT i x') ?_).eqTrans (mul_zero r')
    ipra_enter [hj] with [hdiag, hi] using [subst_inst2, subst_pairT, subst_diagProp]
    ipra_scope j sh₂ Δ₂ shifting [i, r', x']
    refine (Fubini.row_pt (invCellBody A) i' j x'').eqTrans
      ((invCellBody_at A i' j x'').eqTrans ?_)
    ipra_cases (lt_or_le j i') as [hlt, hge] with [hdiag, hi, hj]
    · have hr0 : (lt j i' :: Δ₂) ⊢[PRAAx] rowSum A j i' x'' ≐ zero := by
        unfold rowSum vecSum
        refine (SumTactics.sum_const_of A j zero (pairT i' x'') ?_).eqTrans (mul_zero j)
        ipra_enter [hl] with [hdiag, hi, hj, hlt] using [subst_inst2, subst_pairT, subst_diagProp]
        ipra_scope l sh₃ Δ₃ shifting [j, i', r'', x'']
        have hne_l : Δ₃ ⊢[PRAAx] neg (i'' ≐ l) := .impI (lt_irrefl l .bot
          (lt_congr (.eqRefl l) Prf.hyp0 (lt_of_lt_of_le hl.wk (le_of_lt hlt.wk))))
        exact hdiag_at hdiag hi (lt_of_lt_of_le hl (le_of_lt hj)) hne_l
      exact (congrMul (.eqRefl _) hr0).eqTrans (mul_zero _)
    · have hc0 : (le i' j :: Δ₂) ⊢[PRAAx] colSum A i' j x'' ≐ zero := by
        unfold colSum vecSum
        refine (SumTactics.sum_const_of (transposeCell A) i' zero (pairT j x'') ?_).eqTrans (mul_zero i')
        ipra_enter [hl] with [hdiag, hi, hj, hge] using [subst_inst2, subst_pairT, subst_diagProp]
        ipra_scope l sh₃ Δ₃ shifting [i', j, r'', x'']
        have hne_l : Δ₃ ⊢[PRAAx] neg (l ≐ j') := .impI (lt_irrefl l .bot
          (lt_congr (.eqRefl l) Prf.hyp0.eqSymm (lt_of_lt_of_le hl.wk hge.wk)))
        exact (transposeCell_at A l j' x''').eqTrans
          (hdiag_at hdiag (lt_of_lt_of_le hl (le_of_lt hi)) hj hne_l)
      exact (congrMul hc0 (.eqRefl _)).eqTrans (zero_mul _)
  have hdom : Γ ⊢[PRAAx] domUpperArea A r r x ≐ upperArea (rowSumBody A) r (pairT r x) := by
    have hdec := upperArea_rowSums_decomp (Γ := Γ) A r r x
    exact (hdec.eqTrans ((congrAdd (congrAdd hcol0 (.eqRefl _)) hinv0).eqTrans
      ((congrAdd (zero_add _) (.eqRefl zero)).eqTrans (add_zero _)))).eqSymm
  have hcell : Γ ⊢[PRAAx] cellProdGLOrder A Q r r x ≐
      compProdGLOrder (rowSumBody A) Q r (pairT r x) := by
    unfold cellProdGLOrder compProdGLOrder
    refine prod_congr_bounded (rowProdGLBody A) (ParabolicFlags.compGLBody (rowSumBody A))
      (pairT Q (pairT r x)) (pairT Q (pairT r x)) r ?_
    ipra_enter [hi] with [hdiag] using [subst_inst2, subst_pairT, subst_diagProp]
    ipra_scope i sh Δ shifting [Q, r, x]
    have hrow_eq : Δ ⊢[PRAAx] rowSum A r' i x' ≐ cellVal A i i x' := by
      have h1 : Δ ⊢[PRAAx] rowSum A r' i x' ≐ rowSum A (succ i) i x' := by
        refine SumTactics.sum_cut_at_bounded A hi ?_
        ipra_enter [hk] with [hdiag, hi] using [subst_inst2, subst_pairT, subst_diagProp]
        ipra_scope k sh₂ Δ₂ shifting [i, r', x']
        have hsub : Δ₂ ⊢[PRAAx] lt (succ i' + k) r'' :=
          lt_congr (.eqRefl _) (eq_add_of_le hi).eqSymm
            (le_congr (by ipra_ring : Δ₂ ⊢[PRAAx] succ i' + succ k ≐ succ (succ i' + k)) (.eqRefl _) (add_le_add_left (succ i') hk))
        have hne_k : Δ₂ ⊢[PRAAx] neg (i' ≐ succ i' + k) := .impI (lt_irrefl i' .bot
          (lt_congr (.eqRefl i') Prf.hyp0.eqSymm (lt_of_lt_of_le (le_refl (succ i')) (le_add_right _ _))))
        exact hdiag_at hdiag hi hsub hne_k
      have hpref0 : Δ ⊢[PRAAx] rowSum A i i x' ≐ zero := by
        unfold rowSum vecSum
        refine (SumTactics.sum_const_of A i zero (pairT i x') ?_).eqTrans (mul_zero i)
        ipra_enter [hl] with [hdiag, hi] using [subst_inst2, subst_pairT, subst_diagProp]
        ipra_scope l sh₂ Δ₂ shifting [i, r', x']
        have hne_l : Δ₂ ⊢[PRAAx] neg (i' ≐ l) := .impI (lt_irrefl l .bot
          (lt_congr (.eqRefl l) Prf.hyp0 hl.wk))
        exact hdiag_at hdiag hi (lt_of_lt_of_le hl (le_of_lt hi)) hne_l
      exact h1.eqTrans ((sum_succ A i (pairT i x')).eqTrans
        ((congrAdd hpref0 (.eqRefl _)).eqTrans (zero_add _)))
    have hgl_row : Δ ⊢[PRAAx] compProdGLOrder A Q' r' (pairT i x') ≐
        glOrder Q' (cellVal A i i x') := by
      unfold compProdGLOrder
      have hsp : Δ ⊢[PRAAx]
          ap2 (prodF (ParabolicFlags.compGLBody A)) r' (pairT Q' (pairT i x')) ≐
          ap2 (prodF (ParabolicFlags.compGLBody A)) (succ i) (pairT Q' (pairT i x')) *
            ap2 (prodF (offB (ParabolicFlags.compGLBody A))) (monus r' (succ i))
              (pairT (succ i) (pairT Q' (pairT i x'))) :=
        (congrAp2 (prodF (ParabolicFlags.compGLBody A))
          (eq_add_of_le hi) (.eqRefl _)).eqTrans
          (prod_split_at (ParabolicFlags.compGLBody A) (succ i) (monus r' (succ i)) _)
      have htail : Δ ⊢[PRAAx]
          ap2 (prodF (offB (ParabolicFlags.compGLBody A))) (monus r' (succ i))
            (pairT (succ i) (pairT Q' (pairT i x'))) ≐ one := by
        refine SumTactics.prod_one_of_bounded _ _ (monus r' (succ i)) ?_
        ipra_enter [hk] with [hdiag, hi] using [subst_inst2, subst_pairT, subst_diagProp]
        ipra_scope k sh₂ Δ₂ shifting [i, Q', r', x']
        have hsub : Δ₂ ⊢[PRAAx] lt (succ i' + k) r'' :=
          lt_congr (.eqRefl _) (eq_add_of_le hi).eqSymm
            (le_congr (by ipra_ring : Δ₂ ⊢[PRAAx] succ i' + succ k ≐ succ (succ i' + k)) (.eqRefl _) (add_le_add_left (succ i') hk))
        have hne_k : Δ₂ ⊢[PRAAx] neg (i' ≐ succ i' + k) := .impI (lt_irrefl i' .bot
          (lt_congr (.eqRefl i') Prf.hyp0.eqSymm (lt_of_lt_of_le (le_refl (succ i')) (le_add_right _ _))))
        exact (inst2_offB_pair (ParabolicFlags.compGLBody A) k (succ i') (pairT Q'' (pairT i' x''))).eqTrans
          ((ParabolicFlags.compGLBody_at A Q'' (pairT i' x'') (succ i' + k)).eqTrans
            ((glOrder_congr (.eqRefl Q'') (hdiag_at hdiag hi hsub hne_k)).eqTrans
              (ParabolicFlags.glOrder_zero Q'')))
      have hpref : Δ ⊢[PRAAx]
          ap2 (prodF (ParabolicFlags.compGLBody A)) i (pairT Q' (pairT i x')) ≐ one := by
        refine SumTactics.prod_one_of_bounded _ _ i ?_
        ipra_enter [hl] with [hdiag, hi] using [subst_inst2, subst_pairT, subst_diagProp]
        ipra_scope l sh₂ Δ₂ shifting [i, Q', r', x']
        have hne_l : Δ₂ ⊢[PRAAx] neg (i' ≐ l) := .impI (lt_irrefl l .bot
          (lt_congr (.eqRefl l) Prf.hyp0 hl.wk))
        exact (ParabolicFlags.compGLBody_at A Q'' (pairT i' x'') l).eqTrans
          ((glOrder_congr (.eqRefl Q'') (hdiag_at hdiag hi (lt_of_lt_of_le hl (le_of_lt hi)) hne_l)).eqTrans
            (ParabolicFlags.glOrder_zero Q''))
      have hmid : Δ ⊢[PRAAx]
          ap2 (prodF (ParabolicFlags.compGLBody A)) (succ i) (pairT Q' (pairT i x')) ≐
          glOrder Q' (cellVal A i i x') :=
        (prod_succ (ParabolicFlags.compGLBody A) i (pairT Q' (pairT i x'))).eqTrans
          ((congrMul hpref (ParabolicFlags.compGLBody_at A Q' (pairT i x') i)).eqTrans (one_mul _))
      exact hsp.eqTrans ((congrMul hmid htail).eqTrans (Common.mul_one_right _))
    exact (rowProdGLBody_at A Q' r' x' i).eqTrans
      (hgl_row.eqTrans ((glOrder_congr (.eqRefl Q') (hrow_eq.eqSymm.eqTrans (rowSumBody_at A i r' x').eqSymm)).eqTrans
        (ParabolicFlags.compGLBody_at (rowSumBody A) Q' (pairT r' x') i).eqSymm))
  have hstab : Γ ⊢[PRAAx] twoFlagStabOrder A Q r r x ≐
      parabolicStabOrder (rowSumBody A) Q r (pairT r x) := by
    unfold twoFlagStabOrder parabolicStabOrder
    have hexp : Γ ⊢[PRAAx]
        rowUpperArea A r r x + colUpperArea A r r x + domUpperArea A r r x ≐
        upperArea (rowSumBody A) r (pairT r x) :=
      (congrAdd (congrAdd hrow0 hcol0) hdom).eqTrans
        ((congrAdd (add_zero zero) (.eqRefl _)).eqTrans (zero_add _))
    exact congrMul (congrAp2 powF hexp (.eqRefl Q)) hcell
  exact .andI hrow0 (.andI hcol0 (.andI hinv0 (.andI hdom hstab)))

#print axioms vecSum_mul_decomp
#print axioms upperArea_rowSums_decomp
#print axioms rowUpperArea_transpose
#print axioms colUpperArea_transpose
#print axioms domUpperArea_transpose
#print axioms invUpperArea_transpose
#print axioms upperArea_colSums_decomp
#print axioms cellProdGLOrder_transpose
#print axioms twoFlagStabOrder_transpose
#print axioms compProdGLOrder_rows_split
#print axioms parabolicStab_twoFlag_row
#print axioms glOrder_twoFlag_row
#print axioms parabolicStab_twoFlag_col
#print axioms glOrder_twoFlag_col
#print axioms glOrder_pos
#print axioms twoFlagStabOrder_pos
#print axioms twoFlag_qMultinomial_symmetry
#print axioms qMultinomial_eq_one_of_unsplit
#print axioms compProdGLOrder_eq_of_unsplit
#print axioms rowUpperArea_of_unsplit
#print axioms prodRowQMultinomial_of_unsplit
#print axioms twoFlag_unsplit_stabilizer
#print axioms twoFlag_diagonal_stabilizer

end UnsplitAndDiagonal

end LeanProofs.IPRA.Combinatorics.TwoFlagStabilizer
