import IPRADerivations.Combinatorics.TwoFlagStabilizer
import IPRADerivations.Combinatorics.PrimaryFlagContraction
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.Division

/-! # Two-flag modular-lattice grid splitting, product-poset linear extensions, and Bruhat cell contraction in iPRA

Pure `Combinatorics/` module (zero direct `Analysis/`, `AnalyticNumberTheory/`, or `GRH/` imports;
zero transitive `GRH/` imports; zero `sorryAx`; standard Lean axioms only) formalizing the
two-flag common splitting dimension table, product-poset linear extensions & 4-way Bruhat
block-triangularity, and Bruhat-cell pairing contraction / squarefree orthonormality from
`pra/docs/reports/grh_ipra_proof/single_place_packets.md` (§"Squarefree labels by pairs of flags",
lines 175–194 & item 5):

1. **Section 1 — Modular-lattice / 2D inclusion-exclusion cell dimension table** (7 theorems):
   - `cellDim_at`
   - `cellDim_add_eq`
   - `cellDim_rowPrefixSum`
   - `cellDim_colPrefixSum`
   - `cellDim_rectSum`
   - `cellDim_rowSum_colSum_eq`
   - `cellDim_total_eq`
2. **Section 2 — Product-poset linear extensions & 4-way Bruhat block-triangularity** (6 theorems):
   - `lexIdx_lt_bound`
   - `lexIdx_div_mod`
   - `lexIdx_mono_of_gridLe`
   - `lexIdx_lt_of_gridLt`
   - `colexIdx_lt_of_gridLt`
   - `grid_upper_cell_cases`
3. **Section 3 — Bruhat-cell pairing contraction, squarefree orthonormality & order invariance** (5 theorems):
   - `bruhat_sum_zero_of_all_vanish`
   - `bruhat_sum_collapse_to_unique_cell`
   - `bruhat_matched_product_eq_one`
   - `bruhat_pairing_squarefree_orthonormality`
   - `pairing_order_invariance_sq_norm`
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Combinatorics.FlagGridSplitting

open_ipra
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (vecSum)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (cellVal subst_cellVal cellVal_congr rowSum subst_rowSum colSum subst_colSum
   totalByRows subst_totalByRows totalByCols subst_totalByCols contingency_fubini
   transposeCell transposeCell_at)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius
  (zprod subst_zprod zprod_zero zprod_succ)
open LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction
  (zsum_eq_single_of_vanish)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution and integer-bridge helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem zt_toZ_ofNat_zero {m : ℕ} {Δ : List (Fm PTm m)} :
    ZT.toZ Δ (ZT.ofNat zero) = 0 := by
  simp only [ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_zero, map_zero, sub_self]

private theorem zt_toZ_ofNat_one {m : ℕ} {Δ : List (Fm PTm m)} :
    ZT.toZ Δ (ZT.ofNat one) = 1 := by
  simp only [ZT.ofNat, ZT.toZ, one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
    map_add, map_zero, map_one, sub_zero]
  ring

private theorem subst_var_shift_succ {m : ℕ} (t : PTm m) (u : PTm (m + 1)) :
    Syn.subst (Syn.inst u) (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) t)) =
      Syn.shift t := by
  rw [Syn.subst_subst, Syn.subst_subst]
  simp only [Syn.shift]
  congr 1

private theorem nat_eq_of_add_eq_add_right {a b c : PTm n}
    (h : Γ ⊢[PRAAx] a + c ≐ b + c) :
    Γ ⊢[PRAAx] a ≐ b :=
  add_left_cancel ((add_comm c a).eqTrans (h.eqTrans (add_comm b c)))

private theorem congr_pair_local {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

private theorem congr_monus_local {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] monus a₁ b₁ ≐ monus a₂ b₂ :=
  congrMonus ha hb

private theorem mul_le_mul_right_local {a b k : PTm n}
    (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (a * k) (b * k) := by
  have hd : Γ ⊢[PRAAx] b ≐ a + monus b a := eq_add_of_le h
  have hm : Γ ⊢[PRAAx] b * k ≐ a * k + monus b a * k :=
    (congrMul hd (.eqRefl k)).eqTrans (add_mul a (monus b a) k)
  exact le_congr (.eqRefl (a * k)) hm.eqSymm (le_add_right (a * k) (monus b a * k))

private theorem add_lt_add_of_le_lt {a b c d : PTm n}
    (hab : Γ ⊢[PRAAx] le a b) (hcd : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] lt (a + c) (b + d) := by
  have h1 : Γ ⊢[PRAAx] le (succ (a + c)) (a + d) :=
    le_congr (add_succ a c) (.eqRefl (a + d)) (add_le_add_left a hcd)
  have h2 : Γ ⊢[PRAAx] le (a + d) (b + d) :=
    Common.add_le_add hab (le_refl d)
  exact le_trans h1 h2

private theorem add_lt_add_of_lt_le {a b c d : PTm n}
    (hab : Γ ⊢[PRAAx] lt a b) (hcd : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] lt (a + c) (b + d) :=
  le_congr (congrSucc (add_comm c a)) (add_comm d b) (add_lt_add_of_le_lt hcd hab)

private theorem lt_or_eq_of_le_local {a b : PTm n}
    (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] lt a b ⋎ (a ≐ b) := by
  refine .orE (lt_or_le a b) (.orI₁ Prf.hyp0) ?_
  exact .orI₂ (le_antisymm h.wk Prf.hyp0)

private theorem step_rowSum (A : PTm 2) (J i x : PTm n) :
    Γ ⊢[PRAAx] rowSum A (succ J) i x ≐ rowSum A J i x + cellVal A i J x := by
  unfold rowSum vecSum cellVal
  exact sum_succ' A J (pairT i x)

private theorem step_colSum (A : PTm 2) (I j x : PTm n) :
    Γ ⊢[PRAAx] colSum A (succ I) j x ≐ colSum A I j x + cellVal A I j x := by
  unfold colSum vecSum
  exact (sum_succ' (transposeCell A) I (pairT j x)).eqTrans
    (congrAdd (.eqRefl _) (transposeCell_at A I j x))

private theorem step_totalByRows (A : PTm 2) (I J x : PTm n) :
    Γ ⊢[PRAAx] totalByRows A (succ I) J x ≐ totalByRows A I J x + rowSum A J I x := by
  unfold totalByRows
  exact (sum_succ' (TwoFlagMatching.rowSumBody A) I (pairT J x)).eqTrans
    (congrAdd (.eqRefl _) (TwoFlagMatching.rowSumBody_at A I J x))

/-! ## Core definitions for modular-lattice grid tables and product-poset linear extensions -/

/-- Inclusion-exclusion cell dimension body `(j, ⟨i, x⟩) ↦ (D(i+1,j+1) + D(i,j)) ∸ (D(i,j+1) + D(i+1,j))`. -/
def cellDimBody (D : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let j := var 0
  let x := sndT (var 1)
  monus (cellVal D (succ i) (succ j) x + cellVal D i j x)
    (cellVal D i (succ j) x + cellVal D (succ i) j x)

/-- Supermodularity of the intersection-dimension table `D` on `[0, r] × [0, c]`:
`D(i, j+1) + D(i+1, j) ≤ D(i+1, j+1) + D(i, j)` for all `i < r`, `j < c`. -/
def gridSupermod (D : PTm 2) (r c x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift c)) ⟶
      le (cellVal D (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)) +
            cellVal D (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))
         (cellVal D (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)) +
            cellVal D (var 1) (var 0) (Syn.shift (Syn.shift x)))))

/-- Left boundary condition `D(0, j) = 0` for all `j ≤ c`. -/
def gridZeroLeft (D : PTm 2) (c x : PTm n) : Fm PTm n :=
  Fm.all (le (var 0) (Syn.shift c) ⟶ cellVal D zero (var 0) (Syn.shift x) ≐ zero)

/-- Top boundary condition `D(i, 0) = 0` for all `i ≤ r`. -/
def gridZeroTop (D : PTm 2) (r x : PTm n) : Fm PTm n :=
  Fm.all (le (var 0) (Syn.shift r) ⟶ cellVal D (var 0) zero (Syn.shift x) ≐ zero)

private theorem subst_gridSupermod {k : ℕ} (σ : Fin n → PTm k) (D : PTm 2) (r c x : PTm n) :
    (gridSupermod D r c x).subst σ =
      gridSupermod D (Syn.subst σ r) (Syn.subst σ c) (Syn.subst σ x) := by
  have hup0 : Syn.up (Syn.up σ) 0 = var 0 := rfl
  have hup1 : Syn.up (Syn.up σ) 1 = var 1 := by simp [Syn.up, Syn.shift]
  simp only [gridSupermod, Fm.subst_all, Fm.subst_imp, subst_le, subst_lt, PTm.subst_add,
    PTm.subst_succ, subst_cellVal, Syn.subst_var, Syn.up_zero, hup0, hup1, Syn.subst_up_shift]

private theorem subst_gridZeroLeft {k : ℕ} (σ : Fin n → PTm k) (D : PTm 2) (c x : PTm n) :
    (gridZeroLeft D c x).subst σ = gridZeroLeft D (Syn.subst σ c) (Syn.subst σ x) := by
  simp only [gridZeroLeft, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
    PTm.subst_zero, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem subst_gridZeroTop {k : ℕ} (σ : Fin n → PTm k) (D : PTm 2) (r x : PTm n) :
    (gridZeroTop D r x).subst σ = gridZeroTop D (Syn.subst σ r) (Syn.subst σ x) := by
  simp only [gridZeroTop, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
    PTm.subst_zero, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem gridSupermod_at {D : PTm 2} {r c x i j : PTm n}
    (h : Γ ⊢[PRAAx] gridSupermod D r c x)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] le (cellVal D i (succ j) x + cellVal D (succ i) j x)
      (cellVal D (succ i) (succ j) x + cellVal D i j x) := by
  have hup1 : Syn.up (Syn.inst i) 1 = Syn.shift i := by simp [Syn.up, Syn.inst, Syn.shift]
  have h1 : Γ ⊢[PRAAx] lt i r ⟶ Fm.all (lt (var 0) (Syn.shift c) ⟶
      le (cellVal D (Syn.shift i) (succ (var 0)) (Syn.shift x) +
            cellVal D (succ (Syn.shift i)) (var 0) (Syn.shift x))
         (cellVal D (succ (Syn.shift i)) (succ (var 0)) (Syn.shift x) +
            cellVal D (Syn.shift i) (var 0) (Syn.shift x))) := by
    simpa only [gridSupermod, Fm.subst_imp, Fm.subst_all, subst_le, subst_lt, PTm.subst_add,
      PTm.subst_succ, subst_cellVal, Syn.subst_var, Syn.inst_zero, Syn.up_zero,
      Syn.subst_inst_shift, Syn.shift_subst, Syn.subst_up_shift, hup1] using h.allE i
  have h2 := h1.impE hi
  have h3 : Γ ⊢[PRAAx] lt j c ⟶
      le (cellVal D i (succ j) x + cellVal D (succ i) j x)
         (cellVal D (succ i) (succ j) x + cellVal D i j x) := by
    simpa only [Fm.subst_imp, subst_le, subst_lt, PTm.subst_add, PTm.subst_succ, subst_cellVal,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h2.allE j
  exact h3.impE hj

private theorem gridZeroLeft_at {D : PTm 2} {c x j : PTm n}
    (h : Γ ⊢[PRAAx] gridZeroLeft D c x) (hj : Γ ⊢[PRAAx] le j c) :
    Γ ⊢[PRAAx] cellVal D zero j x ≐ zero := by
  have h1 : Γ ⊢[PRAAx] le j c ⟶ cellVal D zero j x ≐ zero := by
    simpa only [gridZeroLeft, Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE j
  exact h1.impE hj

private theorem gridZeroTop_at {D : PTm 2} {r x i : PTm n}
    (h : Γ ⊢[PRAAx] gridZeroTop D r x) (hi : Γ ⊢[PRAAx] le i r) :
    Γ ⊢[PRAAx] cellVal D i zero x ≐ zero := by
  have h1 : Γ ⊢[PRAAx] le i r ⟶ cellVal D i zero x ≐ zero := by
    simpa only [gridZeroTop, Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact h1.impE hi

/-- Row-major linear extension index `i · c + j` on `[0, r) × [0, c)`. -/
def lexIdx (c i j : PTm n) : PTm n := i * c + j

@[simp] theorem subst_lexIdx {k : ℕ} (σ : Fin n → PTm k) (c i j : PTm n) :
    Syn.subst σ (lexIdx c i j) = lexIdx (Syn.subst σ c) (Syn.subst σ i) (Syn.subst σ j) := by
  simp only [lexIdx, PTm.subst_add, PTm.subst_mul]

/-- Column-major linear extension index `j · r + i` on `[0, r) × [0, c)`. -/
def colexIdx (r i j : PTm n) : PTm n := j * r + i

@[simp] theorem subst_colexIdx {k : ℕ} (σ : Fin n → PTm k) (r i j : PTm n) :
    Syn.subst σ (colexIdx r i j) = colexIdx (Syn.subst σ r) (Syn.subst σ i) (Syn.subst σ j) := by
  simp only [colexIdx, PTm.subst_add, PTm.subst_mul]

/-! ## Section 1: Modular-lattice / 2D inclusion-exclusion cell dimension table -/

/-- Pointwise unfolding of `cellVal (cellDimBody D) i j x`. -/
theorem cellDim_at (D : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] cellVal (cellDimBody D) i j x ≐
      monus (cellVal D (succ i) (succ j) x + cellVal D i j x)
        (cellVal D i (succ j) x + cellVal D (succ i) j x) := by
  have hi : Γ ⊢[PRAAx] fstT (pairT i x) ≐ i := fst_pair i x
  have hx : Γ ⊢[PRAAx] sndT (pairT i x) ≐ x := snd_pair i x
  unfold cellVal cellDimBody
  rw [inst2]
  simp only [PTm.subst_monus, PTm.subst_add, PTm.subst_succ, subst_cellVal,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congr_monus_local
    (congrAdd (cellVal_congr D (congrSucc hi) (.eqRefl (succ j)) hx)
      (cellVal_congr D hi (.eqRefl j) hx))
    (congrAdd (cellVal_congr D hi (.eqRefl (succ j)) hx)
      (cellVal_congr D (congrSucc hi) (.eqRefl j) hx))

/-- Under supermodularity, the truncated difference in `cellDim_at` is exact:
`a_{i,j} + (D(i, j+1) + D(i+1, j)) = D(i+1, j+1) + D(i, j)`. -/
theorem cellDim_add_eq (D : PTm 2) {r c i j x : PTm n}
    (hsup : Γ ⊢[PRAAx] gridSupermod D r c x)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] cellVal (cellDimBody D) i j x + (cellVal D i (succ j) x + cellVal D (succ i) j x) ≐
      cellVal D (succ i) (succ j) x + cellVal D i j x := by
  have hle := gridSupermod_at hsup hi hj
  have hsub := eq_add_of_le hle
  have hstep := congrAdd (Γ := Γ) (cellDim_at D i j x)
    (.eqRefl (cellVal D i (succ j) x + cellVal D (succ i) j x))
  exact hstep.eqTrans ((add_comm _ _).eqTrans hsub.eqSymm)

/-- Row prefix sum telescopes the inclusion-exclusion table:
`(∑_{j < J} a_{i,j}) + (D(i, J) + D(i+1, 0)) = D(i+1, J) + D(i, 0)`. -/
theorem cellDim_rowPrefixSum (D : PTm 2) {r c i J x : PTm n}
    (hsup : Γ ⊢[PRAAx] gridSupermod D r c x)
    (hi : Γ ⊢[PRAAx] lt i r) (hJ : Γ ⊢[PRAAx] le J c) :
    Γ ⊢[PRAAx] rowSum (cellDimBody D) J i x + (cellVal D i J x + cellVal D (succ i) zero x) ≐
      cellVal D (succ i) J x + cellVal D i zero x := by
  have hall : ∀ (K : PTm n), Γ ⊢[PRAAx] le K c ⟶
      rowSum (cellDimBody D) K i x + (cellVal D i K x + cellVal D (succ i) zero x) ≐
        cellVal D (succ i) K x + cellVal D i zero x := by
    intro K
    ipra_induct K using [Fm.subst_imp, Fm.subst_eq, subst_le, PTm.subst_add,
      subst_rowSum, subst_cellVal, PTm.subst_succ, PTm.subst_zero]
    · refine .impI ?_
      have hz : Γ ⊢[PRAAx] rowSum (cellDimBody D) zero i x ≐ zero :=
        sum_zero (cellDimBody D) (pairT i x)
      exact (congrAdd hz.wk (.eqRefl _)).eqTrans ((zero_add _).eqTrans (add_comm _ _))
    · ipra_step [ih] with [hsup, hi]
        using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, PTm.subst_add,
               subst_rowSum, subst_cellVal, PTm.subst_succ, PTm.subst_zero, subst_gridSupermod]
      refine .impI ?_
      let r' : PTm (n + 1) := Syn.subst (fun i => var i.succ) r
      let c' : PTm (n + 1) := Syn.subst (fun i => var i.succ) c
      let i' : PTm (n + 1) := Syn.subst (fun i => var i.succ) i
      let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
      let Δ := le (succ (var 0)) c' ::
        (le (var 0) c' ⟶ rowSum (cellDimBody D) (var 0) i' x' + (cellVal D i' (var 0) x' + cellVal D (succ i') zero x') ≐
          cellVal D (succ i') (var 0) x' + cellVal D i' zero x') ::
        List.map Fm.shift Γ
      have hlt : Δ ⊢[PRAAx] lt (var 0) c' := Prf.hyp0
      have hle : Δ ⊢[PRAAx] le (var 0) c' := le_trans (le_succ_self (var 0)) hlt
      have hih : Δ ⊢[PRAAx]
          rowSum (cellDimBody D) (var 0) i' x' + (cellVal D i' (var 0) x' + cellVal D (succ i') zero x') ≐
          cellVal D (succ i') (var 0) x' + cellVal D i' zero x' := ih.wk.impE hle
      have hcell : Δ ⊢[PRAAx]
          cellVal (cellDimBody D) i' (var 0) x' + (cellVal D i' (succ (var 0)) x' + cellVal D (succ i') (var 0) x') ≐
          cellVal D (succ i') (succ (var 0)) x' + cellVal D i' (var 0) x' :=
        cellDim_add_eq D hsup.wk hi.wk hlt
      have hstep : Δ ⊢[PRAAx]
          rowSum (cellDimBody D) (succ (var 0)) i' x' ≐
          rowSum (cellDimBody D) (var 0) i' x' + cellVal (cellDimBody D) i' (var 0) x' :=
        step_rowSum (cellDimBody D) (var 0) i' x'
      let d00 := cellVal D i' (var 0) x'
      let d01 := cellVal D i' (succ (var 0)) x'
      let d10 := cellVal D (succ i') (var 0) x'
      let d11 := cellVal D (succ i') (succ (var 0)) x'
      let d0z := cellVal D i' zero x'
      let d1z := cellVal D (succ i') zero x'
      have htot : Δ ⊢[PRAAx]
          (rowSum (cellDimBody D) (succ (var 0)) i' x' + (d01 + d1z)) + (d00 + d10) ≐
          (d11 + d0z) + (d00 + d10) := by
        ipra_lc natEq hstep + natEq hih + natEq hcell
      exact nat_eq_of_add_eq_add_right htot
  exact (hall J).impE hJ

/-- Column prefix sum telescopes the inclusion-exclusion table:
`(∑_{i < I} a_{i,j}) + (D(I, j) + D(0, j+1)) = D(I, j+1) + D(0, j)`. -/
theorem cellDim_colPrefixSum (D : PTm 2) {r c I j x : PTm n}
    (hsup : Γ ⊢[PRAAx] gridSupermod D r c x)
    (hI : Γ ⊢[PRAAx] le I r) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] colSum (cellDimBody D) I j x + (cellVal D I j x + cellVal D zero (succ j) x) ≐
      cellVal D I (succ j) x + cellVal D zero j x := by
  have hall : ∀ (K : PTm n), Γ ⊢[PRAAx] le K r ⟶
      colSum (cellDimBody D) K j x + (cellVal D K j x + cellVal D zero (succ j) x) ≐
        cellVal D K (succ j) x + cellVal D zero j x := by
    intro K
    ipra_induct K using [Fm.subst_imp, Fm.subst_eq, subst_le, PTm.subst_add,
      subst_colSum, subst_cellVal, PTm.subst_succ, PTm.subst_zero]
    · refine .impI ?_
      have hz : Γ ⊢[PRAAx] colSum (cellDimBody D) zero j x ≐ zero :=
        sum_zero (transposeCell (cellDimBody D)) (pairT j x)
      exact (congrAdd hz.wk (.eqRefl _)).eqTrans ((zero_add _).eqTrans (add_comm _ _))
    · ipra_step [ih] with [hsup, hj]
        using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, PTm.subst_add,
               subst_colSum, subst_cellVal, PTm.subst_succ, PTm.subst_zero, subst_gridSupermod]
      refine .impI ?_
      let r' : PTm (n + 1) := Syn.subst (fun i => var i.succ) r
      let c' : PTm (n + 1) := Syn.subst (fun i => var i.succ) c
      let j' : PTm (n + 1) := Syn.subst (fun i => var i.succ) j
      let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
      let Δ := le (succ (var 0)) r' ::
        (le (var 0) r' ⟶ colSum (cellDimBody D) (var 0) j' x' + (cellVal D (var 0) j' x' + cellVal D zero (succ j') x') ≐
          cellVal D (var 0) (succ j') x' + cellVal D zero j' x') ::
        List.map Fm.shift Γ
      have hlt : Δ ⊢[PRAAx] lt (var 0) r' := Prf.hyp0
      have hle : Δ ⊢[PRAAx] le (var 0) r' := le_trans (le_succ_self (var 0)) hlt
      have hih : Δ ⊢[PRAAx]
          colSum (cellDimBody D) (var 0) j' x' + (cellVal D (var 0) j' x' + cellVal D zero (succ j') x') ≐
          cellVal D (var 0) (succ j') x' + cellVal D zero j' x' := ih.wk.impE hle
      have hcell : Δ ⊢[PRAAx]
          cellVal (cellDimBody D) (var 0) j' x' + (cellVal D (var 0) (succ j') x' + cellVal D (succ (var 0)) j' x') ≐
          cellVal D (succ (var 0)) (succ j') x' + cellVal D (var 0) j' x' :=
        cellDim_add_eq D hsup.wk hlt hj.wk
      have hstep : Δ ⊢[PRAAx]
          colSum (cellDimBody D) (succ (var 0)) j' x' ≐
          colSum (cellDimBody D) (var 0) j' x' + cellVal (cellDimBody D) (var 0) j' x' :=
        step_colSum (cellDimBody D) (var 0) j' x'
      let d00 := cellVal D (var 0) j' x'
      let d01 := cellVal D (var 0) (succ j') x'
      let d10 := cellVal D (succ (var 0)) j' x'
      let d11 := cellVal D (succ (var 0)) (succ j') x'
      let dz0 := cellVal D zero j' x'
      let dz1 := cellVal D zero (succ j') x'
      have htot : Δ ⊢[PRAAx]
          (colSum (cellDimBody D) (succ (var 0)) j' x' + (d10 + dz1)) + (d00 + d01) ≐
          (d11 + dz0) + (d00 + d01) := by
        ipra_lc natEq hstep + natEq hih + natEq hcell
      exact nat_eq_of_add_eq_add_right htot
  exact (hall I).impE hI

/-- Rectangle sum recovers the intersection-dimension table:
`∑_{i < I} ∑_{j < J} a_{i,j} = D(I, J)` for all `I ≤ r`, `J ≤ c`. -/
theorem cellDim_rectSum (D : PTm 2) {r c I J x : PTm n}
    (hsup : Γ ⊢[PRAAx] gridSupermod D r c x)
    (hzl : Γ ⊢[PRAAx] gridZeroLeft D c x)
    (hzt : Γ ⊢[PRAAx] gridZeroTop D r x)
    (hI : Γ ⊢[PRAAx] le I r) (hJ : Γ ⊢[PRAAx] le J c) :
    Γ ⊢[PRAAx] totalByRows (cellDimBody D) I J x ≐ cellVal D I J x := by
  have hall : ∀ (K : PTm n), Γ ⊢[PRAAx] le K r ⟶
      totalByRows (cellDimBody D) K J x ≐ cellVal D K J x := by
    intro K
    ipra_induct K using [Fm.subst_imp, Fm.subst_eq, subst_le,
      subst_totalByRows, subst_cellVal, PTm.subst_succ, PTm.subst_zero]
    · refine .impI ?_
      have h0 : Γ ⊢[PRAAx] totalByRows (cellDimBody D) zero J x ≐ zero :=
        sum_zero (TwoFlagMatching.rowSumBody (cellDimBody D)) (pairT J x)
      have hz : Γ ⊢[PRAAx] cellVal D zero J x ≐ zero := gridZeroLeft_at hzl hJ
      exact h0.wk.eqTrans hz.wk.eqSymm
    · ipra_step [ih] with [hsup, hzt, hJ]
        using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_totalByRows, subst_cellVal,
               PTm.subst_succ, PTm.subst_zero, subst_gridSupermod, subst_gridZeroTop]
      refine .impI ?_
      let r' : PTm (n + 1) := Syn.subst (fun i => var i.succ) r
      let c' : PTm (n + 1) := Syn.subst (fun i => var i.succ) c
      let J' : PTm (n + 1) := Syn.subst (fun i => var i.succ) J
      let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
      let Δ := le (succ (var 0)) r' ::
        (le (var 0) r' ⟶ totalByRows (cellDimBody D) (var 0) J' x' ≐ cellVal D (var 0) J' x') ::
        List.map Fm.shift Γ
      have hlt : Δ ⊢[PRAAx] lt (var 0) r' := Prf.hyp0
      have hle : Δ ⊢[PRAAx] le (var 0) r' := le_trans (le_succ_self (var 0)) hlt
      have hih : Δ ⊢[PRAAx] totalByRows (cellDimBody D) (var 0) J' x' ≐ cellVal D (var 0) J' x' :=
        ih.wk.impE hle
      have hrow : Δ ⊢[PRAAx]
          rowSum (cellDimBody D) J' (var 0) x' + (cellVal D (var 0) J' x' + cellVal D (succ (var 0)) zero x') ≐
          cellVal D (succ (var 0)) J' x' + cellVal D (var 0) zero x' :=
        cellDim_rowPrefixSum D hsup.wk hlt hJ.wk
      have hz0 : Δ ⊢[PRAAx] cellVal D (var 0) zero x' ≐ zero :=
        gridZeroTop_at hzt.wk hle
      have hz1 : Δ ⊢[PRAAx] cellVal D (succ (var 0)) zero x' ≐ zero :=
        gridZeroTop_at hzt.wk hlt
      have hstep : Δ ⊢[PRAAx]
          totalByRows (cellDimBody D) (succ (var 0)) J' x' ≐
          totalByRows (cellDimBody D) (var 0) J' x' + rowSum (cellDimBody D) J' (var 0) x' :=
        step_totalByRows (cellDimBody D) (var 0) J' x'
      have htot : Δ ⊢[PRAAx]
          totalByRows (cellDimBody D) (succ (var 0)) J' x' ≐ cellVal D (succ (var 0)) J' x' := by
        ipra_lc natEq hstep + natEq hih + natEq hrow + natEq hz0 - natEq hz1
      exact htot
  exact (hall I).impE hI

/-- Full row and column marginals match the flag-step increments:
`(rowSum i) + D(i, c) = D(i+1, c)` and `(colSum j) + D(r, j) = D(r, j+1)`. -/
theorem cellDim_rowSum_colSum_eq (D : PTm 2) {r c i j x : PTm n}
    (hsup : Γ ⊢[PRAAx] gridSupermod D r c x)
    (hzl : Γ ⊢[PRAAx] gridZeroLeft D c x)
    (hzt : Γ ⊢[PRAAx] gridZeroTop D r x)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx]
      (rowSum (cellDimBody D) c i x + cellVal D i c x ≐ cellVal D (succ i) c x) ⋏
      (colSum (cellDimBody D) r j x + cellVal D r j x ≐ cellVal D r (succ j) x) := by
  have hrow := cellDim_rowPrefixSum D hsup hi (le_refl c)
  have hiz := gridZeroTop_at hzt (le_of_lt hi)
  have hiz1 := gridZeroTop_at hzt hi
  have hrow' : Γ ⊢[PRAAx] rowSum (cellDimBody D) c i x + cellVal D i c x ≐ cellVal D (succ i) c x := by
    ipra_lc natEq hrow + natEq hiz - natEq hiz1
  have hcol := cellDim_colPrefixSum D hsup (le_refl r) hj
  have hzj := gridZeroLeft_at hzl (le_of_lt hj)
  have hzj1 := gridZeroLeft_at hzl hj
  have hcol' : Γ ⊢[PRAAx] colSum (cellDimBody D) r j x + cellVal D r j x ≐ cellVal D r (succ j) x := by
    ipra_lc natEq hcol + natEq hzj - natEq hzj1
  exact .andI hrow' hcol'

/-- Both row-by-row and column-by-column total sums equal `D(r, c)`. -/
theorem cellDim_total_eq (D : PTm 2) {r c x : PTm n}
    (hsup : Γ ⊢[PRAAx] gridSupermod D r c x)
    (hzl : Γ ⊢[PRAAx] gridZeroLeft D c x)
    (hzt : Γ ⊢[PRAAx] gridZeroTop D r x) :
    Γ ⊢[PRAAx]
      (totalByRows (cellDimBody D) r c x ≐ cellVal D r c x) ⋏
      (totalByCols (cellDimBody D) r c x ≐ cellVal D r c x) := by
  have hr := cellDim_rectSum D hsup hzl hzt (le_refl r) (le_refl c)
  have hc := (contingency_fubini (cellDimBody D) r c x).eqSymm.eqTrans hr
  exact .andI hr hc

/-! ## Section 2: Product-poset linear extensions & 4-way Bruhat block-triangularity -/

/-- Row-major index stays within `[0, r · c)`. -/
theorem lexIdx_lt_bound {r c i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] lt (lexIdx c i j) (r * c) := by
  unfold lexIdx
  have h1 : Γ ⊢[PRAAx] le (succ (i * c + j)) (i * c + c) :=
    le_congr (add_succ (i * c) j) (.eqRefl (i * c + c)) (add_le_add_left (i * c) hj)
  have h2 : Γ ⊢[PRAAx] i * c + c ≐ succ i * c :=
    ((congrAdd (.eqRefl (i * c)) (one_mul c).eqSymm).eqTrans (add_mul i one c).eqSymm).eqTrans
      (congrMul ((add_succ i zero).eqTrans (congrSucc (add_zero i))) (.eqRefl c))
  have h3 : Γ ⊢[PRAAx] le (succ i * c) (r * c) := mul_le_mul_right_local hi
  exact le_trans (le_congr (.eqRefl _) h2 h1) h3

/-- Row-major encoding is injective via Euclidean division and remainder. -/
theorem lexIdx_div_mod {c i j : PTm n} (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] (quo (lexIdx c i j) c ≐ i) ⋏ (rem (lexIdx c i j) c ≐ j) := by
  refine .orE (zero_or_succ c) ?_ ?_
  · exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl (succ j)) Prf.hyp0 hj.wk) (zero_le _)))
  · have hc : (c ≐ succ (pred c)) :: Γ ⊢[PRAAx] c ≐ succ (pred c) := Prf.hyp0
    have hcomm : (c ≐ succ (pred c)) :: Γ ⊢[PRAAx] lexIdx c i j ≐ c * i + j :=
      congrAdd (mul_comm i c) (.eqRefl j)
    exact div_mod_unique_at hc hcomm hj.wk

/-- `lexIdx c` is monotone with respect to the componentwise product order `(h, l) ≤ (i, j)`. -/
theorem lexIdx_mono_of_gridLe {c h i l j : PTm n}
    (hhi : Γ ⊢[PRAAx] le h i) (hlj : Γ ⊢[PRAAx] le l j) :
    Γ ⊢[PRAAx] le (lexIdx c h l) (lexIdx c i j) := by
  unfold lexIdx
  exact Common.add_le_add (mul_le_mul_right_local hhi) hlj

/-- `lexIdx c` is a strict linear extension of the product poset `[0, r) × [0, c)`. -/
theorem lexIdx_lt_of_gridLt {c h i l j : PTm n}
    (hhi : Γ ⊢[PRAAx] le h i) (_hlj : Γ ⊢[PRAAx] le l j)
    (hl : Γ ⊢[PRAAx] lt l c) (_hj : Γ ⊢[PRAAx] lt j c)
    (hstrict : Γ ⊢[PRAAx] lt h i ⋎ lt l j) :
    Γ ⊢[PRAAx] lt (lexIdx c h l) (lexIdx c i j) := by
  refine .orE hstrict ?_ ?_
  · have hlt : lt h i :: Γ ⊢[PRAAx] lt (lexIdx c h l) (succ h * c) :=
      lexIdx_lt_bound (le_refl (succ h)) hl.wk
    have hle : lt h i :: Γ ⊢[PRAAx] le (succ h * c) (i * c) :=
      mul_le_mul_right_local Prf.hyp0
    have hle2 : lt h i :: Γ ⊢[PRAAx] le (i * c) (lexIdx c i j) :=
      le_add_right (i * c) j
    exact le_trans hlt (le_trans hle hle2)
  · unfold lexIdx
    exact add_lt_add_of_le_lt (mul_le_mul_right_local hhi.wk) Prf.hyp0

/-- `colexIdx r` is also a strict linear extension of the product poset `[0, r) × [0, c)`. -/
theorem colexIdx_lt_of_gridLt {r h i l j : PTm n}
    (hhi : Γ ⊢[PRAAx] le h i) (hlj : Γ ⊢[PRAAx] le l j)
    (hh : Γ ⊢[PRAAx] lt h r) (hi : Γ ⊢[PRAAx] lt i r)
    (hstrict : Γ ⊢[PRAAx] lt h i ⋎ lt l j) :
    Γ ⊢[PRAAx] lt (colexIdx r h l) (colexIdx r i j) :=
  lexIdx_lt_of_gridLt hlj hhi hh hi (.orE hstrict (.orI₂ Prf.hyp0) (.orI₁ Prf.hyp0))

/-- Four-way Bruhat block-triangularity case split for `(h, l) ≤ (i, j)`:
diagonal (`h = i, l = j`), same-row strict (`h = i, l < j`), same-col strict (`h < i, l = j`),
or strictly dominant (`h < i, l < j`). -/
theorem grid_upper_cell_cases {h i l j : PTm n}
    (hhi : Γ ⊢[PRAAx] le h i) (hlj : Γ ⊢[PRAAx] le l j) :
    Γ ⊢[PRAAx]
      ((h ≐ i) ⋏ (l ≐ j)) ⋎
      ((h ≐ i) ⋏ lt l j) ⋎
      (lt h i ⋏ (l ≐ j)) ⋎
      (lt h i ⋏ lt l j) := by
  refine .orE (lt_or_eq_of_le_local hhi) ?_ ?_
  · refine .orE (lt_or_eq_of_le_local hlj.wk) ?_ ?_
    · exact .orI₂ (.orI₂ (.orI₂ (.andI Prf.hyp1 Prf.hyp0)))
    · exact .orI₂ (.orI₂ (.orI₁ (.andI Prf.hyp1 Prf.hyp0)))
  · refine .orE (lt_or_eq_of_le_local hlj.wk) ?_ ?_
    · exact .orI₂ (.orI₁ (.andI Prf.hyp1 Prf.hyp0))
    · exact .orI₁ (.andI Prf.hyp1 Prf.hyp0)

/-! ## Section 3: Bruhat-cell pairing contraction, squarefree orthonormality & order invariance -/

/-- If every Bruhat cell `t < T` falls into one of three vanishing regimes (e.g., split row,
split column, or label mismatch), then the entire signed sum over `[0, T)` is `0`. -/
theorem bruhat_sum_zero_of_all_vanish (W : ZB) (P₁ P₂ P₃ : Fm PTm (n + 1)) {T x : PTm n}
    (hcov : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ (P₁ ⋎ P₂ ⋎ P₃)))
    (hz₁ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₁ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero)))
    (hz₂ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₂ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero)))
    (hz₃ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₃ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (W.sum T x) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [zt_toZ_ofNat_zero]
  refine ZB.toZ_sum_zero_of_all W T x ?_
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift T) :: List.map Fm.shift Γ
  have ht : Δ ⊢[PRAAx] lt (var 0) (Syn.shift T) := Prf.hyp0
  have h1 := (hz₁.allOpen.wk).impE ht
  have h2 := (hz₂.allOpen.wk).impE ht
  have h3 := (hz₃.allOpen.wk).impE ht
  have hc : Δ ⊢[PRAAx] P₁ ⋎ P₂ ⋎ P₃ := (hcov.allOpen.wk).impE ht
  refine .orE hc (h1.wk.impE Prf.hyp0) ?_
  exact .orE Prf.hyp0 (h2.wk.wk.impE Prf.hyp0) (h3.wk.wk.impE Prf.hyp0)

/-- If `t₀ < T` and every other Bruhat cell `t < T` (`t ≠ t₀`) falls into one of three vanishing
regimes (split row, split column, or label mismatch), the pairing sum collapses to cell `t₀`. -/
theorem bruhat_sum_collapse_to_unique_cell (W : ZB) (P₁ P₂ P₃ : Fm PTm (n + 1)) {T t₀ x : PTm n}
    (ht₀ : Γ ⊢[PRAAx] lt t₀ T)
    (hcov : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      neg (var 0 ≐ Syn.shift t₀) ⟶ (P₁ ⋎ P₂ ⋎ P₃)))
    (hz₁ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₁ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero)))
    (hz₂ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₂ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero)))
    (hz₃ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₃ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (W.sum T x) (W.val t₀ x) := by
  refine zsum_eq_single_of_vanish W ht₀ ?_
  refine .allI (.impI (.impI ?_))
  let Δ := neg (var 0 ≐ Syn.shift t₀) :: lt (var 0) (Syn.shift T) :: List.map Fm.shift Γ
  have hne : Δ ⊢[PRAAx] neg (var 0 ≐ Syn.shift t₀) := Prf.hyp0
  have ht : Δ ⊢[PRAAx] lt (var 0) (Syn.shift T) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] P₁ ⋎ P₂ ⋎ P₃ := ((hcov.allOpen.wk.wk).impE ht).impE hne
  have h1 := (hz₁.allOpen.wk.wk).impE ht
  have h2 := (hz₂.allOpen.wk.wk).impE ht
  have h3 := (hz₃.allOpen.wk.wk).impE ht
  refine .orE hc (h1.wk.impE Prf.hyp0) ?_
  exact .orE Prf.hyp0 (h2.wk.wk.impE Prf.hyp0) (h3.wk.wk.impE Prf.hyp0)

/-- If every factor of a signed product equals `1`, the entire product equals `1`. -/
theorem bruhat_matched_product_eq_one (P : ZB) {r x : PTm n}
    (hone : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      ZT.eq (P.val (var 0) (Syn.shift x)) (ZT.ofNat one))) :
    Γ ⊢[PRAAx] ZT.eq (zprod P r x) (ZT.ofNat one) := by
  have hall : ∀ (M : PTm n), Γ ⊢[PRAAx] le M r ⟶ ZT.eq (zprod P M x) (ZT.ofNat one) := by
    intro M
    ipra_induct M using [Fm.subst_imp, subst_le, ZT.subst_eq, subst_zprod, ZT.subst_ofNat, subst_one_local]
    · exact .impI (zprod_zero P x).wk
    · ipra_step [ih] with [hone]
        using [Fm.subst_imp, subst_le, subst_lt, ZT.subst_eq, ZB.subst_val,
               subst_zprod, ZT.subst_ofNat, subst_one_local]
      refine .impI ?_
      let r' : PTm (n + 1) := Syn.subst (fun i => var i.succ) r
      let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
      let Δ := le (succ (var 0)) r' ::
        (le (var 0) r' ⟶ ZT.eq (zprod P (var 0) x') (InductTactics.ztShift (ZT.ofNat one))) ::
        List.map Fm.shift Γ
      have hlt : Δ ⊢[PRAAx] lt (var 0) r' := Prf.hyp0
      have hle : Δ ⊢[PRAAx] le (var 0) r' := le_trans (le_succ_self (var 0)) hlt
      have hih0 : Δ ⊢[PRAAx] ZT.eq (zprod P (var 0) x') (InductTactics.ztShift (ZT.ofNat one)) :=
        ih.wk.impE hle
      have hih : Δ ⊢[PRAAx] ZT.eq (zprod P (var 0) x') (ZT.ofNat one) := by
        simpa only [InductTactics.ztShift, ZT.subst_ofNat, subst_one_local] using hih0
      have hfac : Δ ⊢[PRAAx] ZT.eq (P.val (var 0) x') (ZT.ofNat one) := by
        have h0 : Δ ⊢[PRAAx] lt (var 0) r' ⟶ ZT.eq (P.val (var 0) x') (ZT.ofNat one) := by
          simpa only [r', x', Syn.shift, Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_val,
            ZT.subst_ofNat, subst_one_local, Syn.subst_var, Syn.inst_zero, subst_var_shift_succ] using
            hone.wk.allE (var 0)
        exact h0.impE hlt
      apply ZT.derive
      have hsz : ZT.toZ Δ (InductTactics.ztShift (ZT.ofNat one)) = 1 := by
        simpa only [InductTactics.ztShift, ZT.subst_ofNat, subst_one_local] using
          zt_toZ_ofNat_one (Δ := Δ)
      rw [ZT.toZ_eq (zprod_succ P (var 0) x'), ZT.toZ_mul,
        ZT.toZ_eq hih, ZT.toZ_eq hfac, zt_toZ_ofNat_one, hsz]
      ring
  exact (hall r).impE (le_refl r)

/-- **Squarefree two-flag Bruhat pairing orthonormality**:
on a uniquely matched cell `t₀ < T` whose contribution factors as `∏_{i < r} P(i, x)` with every
matched factor equal to `1`, the pairing sum equals `1`. -/
theorem bruhat_pairing_squarefree_orthonormality (W P : ZB) (P₁ P₂ P₃ : Fm PTm (n + 1))
    {T t₀ r x : PTm n}
    (ht₀ : Γ ⊢[PRAAx] lt t₀ T)
    (hcov : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      neg (var 0 ≐ Syn.shift t₀) ⟶ (P₁ ⋎ P₂ ⋎ P₃)))
    (hz₁ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₁ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero)))
    (hz₂ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₂ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero)))
    (hz₃ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ P₃ ⟶
      ZT.eq (W.val (var 0) (Syn.shift x)) (ZT.ofNat zero)))
    (hdiag : Γ ⊢[PRAAx] ZT.eq (W.val t₀ x) (zprod P r x))
    (hone : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      ZT.eq (P.val (var 0) (Syn.shift x)) (ZT.ofNat one))) :
    Γ ⊢[PRAAx] ZT.eq (W.sum T x) (ZT.ofNat one) := by
  have hcol := bruhat_sum_collapse_to_unique_cell W P₁ P₂ P₃ ht₀ hcov hz₁ hz₂ hz₃
  have hprod := bruhat_matched_product_eq_one P hone
  apply ZT.derive
  rw [ZT.toZ_eq hcol, ZT.toZ_eq hdiag, ZT.toZ_eq hprod]

/-- **Order-independence from matching Gram pairings**:
if `⟨Ξ₁, Ξ₁⟩ = ⟨Ξ₁, Ξ₂⟩ = ⟨Ξ₂, Ξ₁⟩ = ⟨Ξ₂, Ξ₂⟩ = D`, then the expanded squared norm
`⟨Ξ₁ - Ξ₂, Ξ₁ - Ξ₂⟩ = G₁₁ - G₁₂ - G₂₁ + G₂₂` vanishes identically. -/
theorem pairing_order_invariance_sq_norm {G₁₁ G₁₂ G₂₁ G₂₂ D : ZT n}
    (h₁₁ : Γ ⊢[PRAAx] ZT.eq G₁₁ D) (h₁₂ : Γ ⊢[PRAAx] ZT.eq G₁₂ D)
    (h₂₁ : Γ ⊢[PRAAx] ZT.eq G₂₁ D) (h₂₂ : Γ ⊢[PRAAx] ZT.eq G₂₂ D) :
    Γ ⊢[PRAAx] ZT.eq (G₁₁ - G₁₂ - G₂₁ + G₂₂) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_sub,
    ZT.toZ_eq h₁₁, ZT.toZ_eq h₁₂, ZT.toZ_eq h₂₁, ZT.toZ_eq h₂₂, zt_toZ_ofNat_zero]
  ring

end LeanProofs.IPRA.Combinatorics.FlagGridSplitting

#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_at
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_add_eq
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_rowPrefixSum
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_colPrefixSum
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_rectSum
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_rowSum_colSum_eq
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.cellDim_total_eq
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.lexIdx_lt_bound
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.lexIdx_div_mod
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.lexIdx_mono_of_gridLe
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.lexIdx_lt_of_gridLt
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.colexIdx_lt_of_gridLt
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.grid_upper_cell_cases
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.bruhat_sum_zero_of_all_vanish
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.bruhat_sum_collapse_to_unique_cell
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.bruhat_matched_product_eq_one
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.bruhat_pairing_squarefree_orthonormality
#print axioms LeanProofs.IPRA.Combinatorics.FlagGridSplitting.pairing_order_invariance_sq_norm
