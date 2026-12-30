import IPRADerivations.Combinatorics.FiniteFieldMatrixRank
import IPRADerivations.Combinatorics.SubspaceMobius
import IPRADerivations.Combinatorics.TwoFlagStabilizer
import IPRADerivations.Combinatorics.TwoFlagMatching
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.ProdLemmas

/-! # Primary subspace-lattice contraction, split-row/column annihilation, and squarefree diagonal survival in iPRA

Pure `Combinatorics/` module (zero direct `Analysis/`, `AnalyticNumberTheory/`, or `GRH/` imports;
zero transitive `GRH/` imports; zero `sorryAx`; standard Lean axioms only) assembling Waves 70–73
into the exact contraction and survival theorems from
`pra/docs/reports/grh_ipra_proof/single_place_packets.md` (lines 107–114 & 185–194):

1. **Section 1 — General `ZB.sum` and `zprod` contraction & product laws** (4 theorems):
   - `zsum_eq_single_of_vanish`
   - `zprod_zero_of_zero_factor`
   - `zprod_mul_distrib`
   - `zprod_ofNat_eq_prod`
2. **Section 2 — Subspace-lattice primary `L²`-norm contraction** (4 theorems):
   - `primarySubspaceWeightedBody_at`
   - `primarySubspaceWeightedSum_collapse`
   - `primarySubspaceWeightedSum_collapse_of_rankAvg`
   - `primaryL2Norm_cleared`
3. **Section 3 — Split-row and split-column strict-block annihilation** (7 theorems):
   - `splitRow_offDiag_pos`, `splitCol_offDiag_pos`
   - `splitRow_prefix_suffix_pos`
   - `splitRow_strict_block_annihilation`, `splitCol_strict_block_annihilation`
   - `splitRow_kills_zprod`, `splitCol_kills_zprod`
4. **Section 4 — Squarefree diagonal survival and multi-factor cleared primary-norm product** (2 theorems):
   - `squarefree_self_matching_stabilizer`
   - `multiFactor_primary_norm_cleared`
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction

open_ipra
open LeanProofs.IPRA.Common (one_le_two one_le_mul one_le_monus_of_lt mul_one_right)
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase subst_staircase)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInjective)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial
  (qBinom subst_qBinom qBinom_self qFactorial_congr subst_qFactorial)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (glOrder staircase_congr vecSum vecOffDiag vecOffDiag_ge_of_pair parabolicStabOrder upperArea)
open LeanProofs.IPRA.Combinatorics.FrameMoments (sign subst_sign)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius
  (zprod subst_zprod zprod_zero zprod_succ zprod_ext primaryWeight subst_primaryWeight
   primary_norm_cleared_identity)
open LeanProofs.IPRA.Combinatorics.FiniteFieldMatrixRank
  (primaryRankAvg subst_primaryRankAvg primaryRankAvg_strict_block_cancellation)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (cellVal subst_cellVal transposeCell transposeCell_at rowSum rowOffDiag
   colSum colOffDiag rowSumBody rowMatchBody unsplitRows unsplitCols labelCompat
   squarefree_self_matching_id)
open LeanProofs.IPRA.Combinatorics.TwoFlagStabilizer
  (rowUpperArea colUpperArea domUpperArea invUpperArea twoFlagStabOrder
   twoFlag_diagonal_stabilizer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, congruence, and integer-bridge helpers -/

private theorem zt_toZ_ofNat_zero {m : ℕ} {Δ : List (Fm PTm m)} :
    ZT.toZ Δ (ZT.ofNat zero) = 0 := by
  simp only [ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_zero, map_zero, sub_self]

private theorem zt_toZ_ofNat_one {m : ℕ} {Δ : List (Fm PTm m)} :
    ZT.toZ Δ (ZT.ofNat one) = 1 := by
  simp only [ZT.ofNat, ZT.toZ, one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
    map_add, map_zero, map_one, sub_zero]
  ring

private theorem zt_toZ_ofNat_mul {m : ℕ} {Δ : List (Fm PTm m)} (a b : PTm m) :
    ZT.toZ Δ (ZT.ofNat (a * b)) = ZT.toZ Δ (ZT.ofNat a) * ZT.toZ Δ (ZT.ofNat b) := by
  simp only [ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_zero,
    map_mul, map_zero, sub_zero]

private theorem zt_toZ_ofNat_congr {m : ℕ} {Δ : List (Fm PTm m)} {a b : PTm m}
    (h : Δ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Δ (ZT.ofNat a) = ZT.toZ Δ (ZT.ofNat b) := by
  simp only [ZT.ofNat, ZT.toZ, natEq h]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pw, subst_ap2]

private theorem inst_up_shift {m : ℕ} (t : PTm m) (u : PTm (m + 1)) :
    Syn.subst (Syn.inst u) (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) t)) = Syn.shift t := by
  rw [Syn.subst_subst, Syn.subst_subst]
  simp only [Syn.shift]
  congr 1

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem subst_glOrder_local {k r : ℕ} (σ : Fin k → PTm r) (Q m : PTm k) :
    Syn.subst σ (glOrder Q m) = glOrder (Syn.subst σ Q) (Syn.subst σ m) := by
  simp only [glOrder, PTm.subst_mul, subst_staircase, subst_qFactorial]

private theorem subst_vecSum_local {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (m x : PTm k) :
    Syn.subst σ (vecSum A m x) = vecSum A (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [vecSum, subst_ap2]

private theorem congrPairT {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

private theorem congrSign_local {a₁ a₂ : PTm n} (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) :
    Γ ⊢[PRAAx] ZT.eq (sign a₁) (sign a₂) := by
  have hp : Γ ⊢[PRAAx] (sign a₁).pos ≐ (sign a₂).pos := by
    ipra_congr (sign (var 0)).pos with [ha] using [subst_sign]
  have hm : Γ ⊢[PRAAx] (sign a₁).neg ≐ (sign a₂).neg := by
    ipra_congr (sign (var 0)).neg with [ha] using [subst_sign]
  exact ZT.eq_of_parts hp hm

private theorem congrPred_local {a₁ a₂ : PTm n} (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) :
    Γ ⊢[PRAAx] pred a₁ ≐ pred a₂ := by
  ipra_congr (pred (var 0) : PTm 1) with [ha] using [PTm.subst_pred]

private theorem qBinom_congr_local {Q₁ Q₂ m₁ m₂ k₁ k₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] qBinom Q₁ m₁ k₁ ≐ qBinom Q₂ m₂ k₂ := by
  ipra_congr (qBinom (var 0) (var 1) (var 2)) with [hQ, hm, hk] using [subst_qBinom]

private theorem primaryWeight_congr_local {Q₁ Q₂ b₁ b₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] ZT.eq (primaryWeight Q₁ b₁) (primaryWeight Q₂ b₂) := by
  have hp : Γ ⊢[PRAAx] (primaryWeight Q₁ b₁).pos ≐ (primaryWeight Q₂ b₂).pos := by
    ipra_congr (primaryWeight (var 0) (var 1)).pos with [hQ, hb] using [subst_primaryWeight]
  have hm : Γ ⊢[PRAAx] (primaryWeight Q₁ b₁).neg ≐ (primaryWeight Q₂ b₂).neg := by
    ipra_congr (primaryWeight (var 0) (var 1)).neg with [hQ, hb] using [subst_primaryWeight]
  exact ZT.eq_of_parts hp hm

private theorem primaryRankAvg_congr_local {Q₁ Q₂ j₁ j₂ c₁ c₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] ZT.eq (primaryRankAvg Q₁ j₁ c₁) (primaryRankAvg Q₂ j₂ c₂) := by
  have hp : Γ ⊢[PRAAx] (primaryRankAvg Q₁ j₁ c₁).pos ≐ (primaryRankAvg Q₂ j₂ c₂).pos := by
    ipra_congr (primaryRankAvg (var 0) (var 1) (var 2)).pos
      with [hQ, hj, hc] using [subst_primaryRankAvg]
  have hm : Γ ⊢[PRAAx] (primaryRankAvg Q₁ j₁ c₁).neg ≐ (primaryRankAvg Q₂ j₂ c₂).neg := by
    ipra_congr (primaryRankAvg (var 0) (var 1) (var 2)).neg
      with [hQ, hj, hc] using [subst_primaryRankAvg]
  exact ZT.eq_of_parts hp hm

private theorem glOrder_congr_local {Q₁ Q₂ m₁ m₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] glOrder Q₁ m₁ ≐ glOrder Q₂ m₂ :=
  congrMul (staircase_congr hQ hm) (qFactorial_congr hQ hm)

private theorem zt_eq_mul_of_left {a₁ a₂ b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a₁ a₂) :
    Γ ⊢[PRAAx] ZT.eq (a₁ * b) (a₂ * b) := by
  apply ZT.derive; rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq h]

private theorem zt_eq_mul_of_right {a b₁ b₂ : ZT n} (h : Γ ⊢[PRAAx] ZT.eq b₁ b₂) :
    Γ ⊢[PRAAx] ZT.eq (a * b₁) (a * b₂) := by
  apply ZT.derive; rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq h]

/-! ## Section 1: General `ZB.sum` and `zprod` contraction and product laws -/

/-- If `F(k, x) = 0` for all `k < N` with `k ≠ k₀`, and `k₀ < N`, then
`∑_{k < N} F(k, x) = F(k₀, x)`. Thin `ZT.eq` wrapper around `SignedSumLemmas.toZ_sum_point`. -/
theorem zsum_eq_single_of_vanish (F : ZB) {N k₀ x : PTm n}
    (hk₀ : Γ ⊢[PRAAx] lt k₀ N)
    (hzero : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      LeanProofs.IPRA.neg (var 0 ≐ Syn.shift k₀) ⟶
      ZT.eq (F.val (var 0) (Syn.shift x)) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (F.sum N x) (F.val k₀ x) :=
  ZT.derive (ZB.toZ_sum_point F hk₀ hzero)

/-- If some factor `f(k, x)` with `k < N` vanishes, then the entire signed product
`∏_{i < N} f(i, x)` vanishes. -/
theorem zprod_zero_of_zero_factor (f : ZB) {N k x : PTm n}
    (hk : Γ ⊢[PRAAx] lt k N)
    (hz : Γ ⊢[PRAAx] ZT.eq (f.val k x) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq (zprod f N x) (ZT.ofNat zero) := by
  have hall : ∀ (M : PTm n), Γ ⊢[PRAAx] lt k M ⟶ ZT.eq (zprod f M x) (ZT.ofNat zero) := by
    intro M
    ipra_induct M using [Fm.subst_imp, subst_lt, ZT.subst_eq, subst_zprod, ZT.subst_ofNat, PTm.subst_zero]
    · refine .impI ?_
      exact .botE _ (succ_ne_zero (a := k) (le_antisymm Prf.hyp0 (zero_le _)))
    · ipra_step [ih] with [hz]
        using [Fm.subst_imp, subst_lt, ZT.subst_eq, subst_zprod, ZT.subst_ofNat, PTm.subst_zero, ZB.subst_val]
      rw [show InductTactics.ztShift (ZT.ofNat (zero : PTm n)) = ZT.ofNat zero by
        simp only [InductTactics.ztShift, ZT.subst_ofNat, PTm.subst_zero]] at ih hz ⊢
      refine .impI ?_
      let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
      let k' : PTm (n + 1) := Syn.subst (fun i => var i.succ) k
      let Δ0 : List (Fm PTm (n + 1)) :=
        (lt k' (var 0) ⟶ ZT.eq (zprod f (var 0) x') (ZT.ofNat zero)) :: List.map Fm.shift Γ
      let Δ : List (Fm PTm (n + 1)) := lt k' (succ (var 0)) :: Δ0
      have hle : Δ ⊢[PRAAx] le k' (var 0) := Order.le_of_lt_succ Prf.hyp0
      have hstep : Δ ⊢[PRAAx] ZT.eq (zprod f (var 0) x' * f.val (var 0) x') (ZT.ofNat zero) := by
        refine .orE (lt_or_eq_of_le hle) ?_ ?_
        · apply ZT.derive
          have hlt0 : (lt k' (var 0) :: Δ) ⊢[PRAAx] lt k' (var 0) := Prf.hyp0
          have hih0 : (lt k' (var 0) :: Δ) ⊢[PRAAx] ZT.eq (zprod f (var 0) x') (ZT.ofNat zero) :=
            ih.wk.wk.impE hlt0
          rw [ZT.toZ_mul, ZT.toZ_eq hih0, zt_toZ_ofNat_zero]
          ring
        · apply ZT.derive
          have heq : ((k' ≐ var 0) :: Δ) ⊢[PRAAx] var 0 ≐ k' := Prf.hyp0.eqSymm
          have hval : ((k' ≐ var 0) :: Δ) ⊢[PRAAx] ZT.eq (f.val (var 0) x') (f.val k' x') :=
            ZT.derive (ZB.toZ_val_congr f heq (.eqRefl _))
          have hz_sh : ((k' ≐ var 0) :: Δ) ⊢[PRAAx] ZT.eq (f.val k' x') (ZT.ofNat zero) :=
            hz.wk.wk
          rw [ZT.toZ_mul, ZT.toZ_eq hval, ZT.toZ_eq hz_sh, zt_toZ_ofNat_zero]
          ring
      apply ZT.derive
      have hsucc := zprod_succ (Γ := Δ) f (var 0) x'
      change ZT.toZ Δ (zprod f (succ (var 0)) x') = ZT.toZ Δ (ZT.ofNat zero)
      rw [ZT.toZ_eq hsucc, ZT.toZ_eq hstep]
  have h1 : Γ ⊢[PRAAx] lt k N ⟶ ZT.eq (zprod f N x) (ZT.ofNat zero) := by
    simpa using hall N
  exact h1.impE hk

/-- Signed product distributes over pointwise multiplication:
`∏_{i < N} (f(i, x) · g(i, x)) = (∏_{i < N} f(i, x)) · (∏_{i < N} g(i, x))`. -/
theorem zprod_mul_distrib (f g : ZB) (N x : PTm n) :
    let fg : ZB :=
      let v := f.val (var 0) (var 1) * g.val (var 0) (var 1)
      ⟨v.pos, v.neg⟩
    Γ ⊢[PRAAx] ZT.eq (zprod fg N x) (zprod f N x * zprod g N x) := by
  intro fg
  have hfg_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i y : PTm m),
      Δ ⊢[PRAAx] ZT.eq (fg.val i y) (f.val i y * g.val i y) := by
    intro m Δ i y
    apply ZT.derive
    rw [ZB.val]; dsimp only [fg]
    change ZT.toZ Δ (ZT.subst ![i, y] (f.val (var 0) (var 1) * g.val (var 0) (var 1))) =
      ZT.toZ Δ (f.val i y * g.val i y)
    simp only [ZT.subst_mul, ZB.subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_induct N using [ZT.subst_eq, ZT.subst_mul, subst_zprod]
  · apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_eq (zprod_zero fg x), ZT.toZ_eq (zprod_zero f x),
      ZT.toZ_eq (zprod_zero g x), zt_toZ_ofNat_one]
    ring
  · ipra_step [ih] using [ZT.subst_eq, ZT.subst_mul, subst_zprod]
    let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
    let Δ := (ZT.eq (zprod fg (var 0) x') (zprod f (var 0) x' * zprod g (var 0) x')) :: List.map Fm.shift Γ
    apply ZT.derive
    change ZT.toZ Δ (zprod fg (succ (var 0)) x') =
      ZT.toZ Δ (zprod f (succ (var 0)) x' * zprod g (succ (var 0)) x')
    rw [ZT.toZ_eq (zprod_succ (Γ := Δ) fg (var 0) x'),
      ZT.toZ_mul, ZT.toZ_eq ih, ZT.toZ_eq (hfg_at (Δ := Δ) (var 0) x'),
      ZT.toZ_mul, ZT.toZ_mul]
    rw [ZT.toZ_mul,
      ZT.toZ_eq (zprod_succ (Γ := Δ) f (var 0) x'),
      ZT.toZ_eq (zprod_succ (Γ := Δ) g (var 0) x'),
      ZT.toZ_mul, ZT.toZ_mul]
    ring

/-- Embedding a natural primitive-recursive product into `zprod`:
`∏_{i < N} ofNat(b(i, x)) = ofNat(∏_{i < N} b(i, x))`. -/
theorem zprod_ofNat_eq_prod (b : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (zprod (ZB.ofNat b) N x) (ZT.ofNat (ap2 (prodF b) N x)) := by
  ipra_induct N using [ZT.subst_eq, subst_zprod, ZT.subst_ofNat, subst_ap2]
  · apply ZT.derive
    rw [ZT.toZ_eq (zprod_zero (ZB.ofNat b) x), zt_toZ_ofNat_congr (prod_zero b x)]
  · ipra_step [ih] using [ZT.subst_eq, subst_zprod, ZT.subst_ofNat, subst_ap2]
    let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
    let Δ := (ZT.eq (zprod (ZB.ofNat b) (var 0) x') (ZT.ofNat (ap2 (prodF b) (var 0) x'))) :: List.map Fm.shift Γ
    apply ZT.derive
    change ZT.toZ Δ (zprod (ZB.ofNat b) (succ (var 0)) x') =
      ZT.toZ Δ (ZT.ofNat (ap2 (prodF b) (succ (var 0)) x'))
    have hval : ZT.toZ Δ ((ZB.ofNat b).val (var 0) x') =
        ZT.toZ Δ (ZT.ofNat (inst2 b (var 0) x')) := by
      simp only [ZB.val, ZB.ofNat, ZT.ofNat, ZT.toZ, inst2, PTm.subst_zero]
    rw [ZT.toZ_eq (zprod_succ (Γ := Δ) (ZB.ofNat b) (var 0) x'),
      ZT.toZ_mul, ZT.toZ_eq ih, hval,
      zt_toZ_ofNat_congr (prod_succ (Γ := Δ) b (var 0) x'),
      zt_toZ_ofNat_mul]
    rfl

/-! ## Section 2: Subspace-lattice primary `L²`-norm contraction -/

/-- Summand body `(-1)^{j-1} · j · Q^{j(j-1)/2} · [r choose j]_Q · F(j, x)` with parameter
`p = ⟨⟨Q, r⟩, x⟩`. -/
def primarySubspaceWeightedBody (F : ZB) : ZB :=
  let Q' := fstT (fstT (var 1))
  let r' := sndT (fstT (var 1))
  let x' := sndT (var 1)
  let v := sign (pred (var 0)) *
    ZT.ofNat (var 0 * staircase Q' (var 0) * qBinom Q' r' (var 0)) *
    F.val (var 0) x'
  ⟨v.pos, v.neg⟩

/-- Subspace-lattice weighted sum
`∑_{j ≤ r} (-1)^{j-1} · j · Q^{j(j-1)/2} · [r choose j]_Q · F(j, x)`. -/
def primarySubspaceWeightedSum (F : ZB) (Q r x : PTm n) : ZT n :=
  (primarySubspaceWeightedBody F).sum (succ r) (pairT (pairT Q r) x)

@[simp] theorem subst_primarySubspaceWeightedSum {k : ℕ} (σ : Fin n → PTm k)
    (F : ZB) (Q r x : PTm n) :
    (primarySubspaceWeightedSum F Q r x).subst σ =
      primarySubspaceWeightedSum F (Syn.subst σ Q) (Syn.subst σ r) (Syn.subst σ x) := by
  simp only [primarySubspaceWeightedSum, ZB.subst_sum, PTm.subst_succ, subst_pairT]

/-- Pointwise unfolding of `primarySubspaceWeightedBody`. -/
theorem primarySubspaceWeightedBody_at (F : ZB) (Q r x j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((primarySubspaceWeightedBody F).val j (pairT (pairT Q r) x))
      (sign (pred j) * ZT.ofNat (j * staircase Q j * qBinom Q r j) * F.val j x) := by
  let p := pairT (pairT Q r) x
  have hQr : Γ ⊢[PRAAx] fstT p ≐ pairT Q r := fst_pair _ _
  have hQ : Γ ⊢[PRAAx] fstT (fstT p) ≐ Q := (congrFst hQr).eqTrans (fst_pair _ _)
  have hr : Γ ⊢[PRAAx] sndT (fstT p) ≐ r := (congrSnd hQr).eqTrans (snd_pair _ _)
  have hx : Γ ⊢[PRAAx] sndT p ≐ x := snd_pair _ _
  apply ZT.derive
  rw [ZB.val]; dsimp only [primarySubspaceWeightedBody]
  change ZT.toZ Γ (ZT.subst ![j, p] (sign (pred (var 0)) *
    ZT.ofNat (var 0 * staircase (fstT (fstT (var 1))) (var 0) *
      qBinom (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) *
    F.val (var 0) (sndT (var 1)))) = _
  simp only [ZT.subst_mul, subst_sign, PTm.subst_pred, ZT.subst_ofNat, PTm.subst_mul,
    subst_staircase, subst_qBinom, ZB.subst_val, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
  have hnat : Γ ⊢[PRAAx]
      j * staircase (fstT (fstT p)) j * qBinom (fstT (fstT p)) (sndT (fstT p)) j ≐
      j * staircase Q j * qBinom Q r j :=
    congrMul (congrMul (.eqRefl j) (staircase_congr hQ (.eqRefl j)))
      (qBinom_congr_local hQ hr (.eqRefl j))
  rw [zt_toZ_ofNat_congr hnat, ZT.toZ_eq (ZB.toZ_val_congr F (.eqRefl j) hx |> ZT.derive)]

/-- **Subspace-lattice contraction** (`single_place_packets.md`, lines 107–114):
for `Q ≥ 2` and `r ≥ 1`, if `F(j, x) = 0` for every `1 ≤ j < r`, then the subspace-weighted
sum collapses to the top term `j = r`:
`∑_{j ≤ r} (-1)^{j-1} j Q^{\binom j2} [r choose j]_Q F(j, x) = (-1)^{r-1} r Q^{\binom r2} F(r, x)`. -/
theorem primarySubspaceWeightedSum_collapse (F : ZB) {Q r x : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hr : Γ ⊢[PRAAx] le one r)
    (hvan : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (var 0) ⟶
      ZT.eq (F.val (var 0) (Syn.shift x)) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq
      (primarySubspaceWeightedSum F Q r x)
      (sign (pred r) * ZT.ofNat (r * staircase Q r) * F.val r x) := by
  let _ := hr
  have hsingle := zsum_eq_single_of_vanish (Γ := Γ) (primarySubspaceWeightedBody F)
    (le_refl (succ r)) (x := pairT (pairT Q r) x) ?_
  · apply ZT.derive
    rw [primarySubspaceWeightedSum, ZT.toZ_eq hsingle,
      ZT.toZ_eq (primarySubspaceWeightedBody_at F Q r x r),
      ZT.toZ_mul, ZT.toZ_mul,
      zt_toZ_ofNat_congr ((congrMul (.eqRefl _) (qBinom_self hQ r)).eqTrans (mul_one_right _))]
    rw [ZT.toZ_mul, ZT.toZ_mul]
  · ipra_enter [hj, hne] with [hvan] using [ZB.subst_val, subst_pairT, ZT.subst_eq, ZT.subst_ofNat, PTm.subst_zero]
    ipra_scope j sh Δ shifting [Q, r, x]
    have hj_lt_r : Δ ⊢[PRAAx] lt j r' := by
      have hle : Δ ⊢[PRAAx] le j r' := Order.le_of_lt_succ hj
      refine .orE (lt_or_eq_of_le hle) Prf.hyp0 ?_
      exact .botE _ (hne.wk.impE Prf.hyp0)
    have hterm0 : Δ ⊢[PRAAx] ZT.eq
        (sign (pred j) * ZT.ofNat (j * staircase Q' j * qBinom Q' r' j) * F.val j x')
        (ZT.ofNat zero) := by
      refine .orE (zero_or_succ j) ?_ ?_
      · apply ZT.derive
        have hj0 : (j ≐ zero) :: Δ ⊢[PRAAx] j ≐ zero := Prf.hyp0
        have hz_nat : (j ≐ zero) :: Δ ⊢[PRAAx] j * staircase Q' j * qBinom Q' r' j ≐ zero :=
          (congrMul (congrMul hj0 (.eqRefl _)) (.eqRefl _)).eqTrans
            ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))
        rw [ZT.toZ_mul, ZT.toZ_mul, zt_toZ_ofNat_congr hz_nat, zt_toZ_ofNat_zero]
        ring
      · apply ZT.derive
        let Δ1 := (j ≐ succ (pred j)) :: Δ
        have hj1 : Δ1 ⊢[PRAAx] le one j :=
          le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le (pred j)))
        have h0 : Δ1 ⊢[PRAAx] lt j r' ⟶ le one j ⟶ ZT.eq (F.val j x') (ZT.ofNat zero) := by
          simpa only [j, r', x', sh, Fm.subst_imp, subst_lt, subst_le, ZT.subst_eq,
            ZB.subst_val, ZT.subst_ofNat, PTm.subst_zero, subst_one_local,
            Syn.subst_var, Syn.inst_zero, inst_up_shift] using
            (hvan.wk (ψ := j ≐ succ (pred j))).allE j
        rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq ((h0.impE hj_lt_r.wk).impE hj1), zt_toZ_ofNat_zero]
        ring
    apply ZT.derive
    change ZT.toZ Δ ((primarySubspaceWeightedBody F).val j (pairT (pairT Q' r') x')) = ZT.toZ Δ (ZT.ofNat zero)
    rw [ZT.toZ_eq (primarySubspaceWeightedBody_at F Q' r' x' j), ZT.toZ_eq hterm0]

/-- Subspace-lattice contraction driven directly by `FiniteFieldMatrixRank.primaryRankAvg`:
if `F(j, x) = G(j, x) · primaryRankAvg Q j (r ∸ j)` for every `1 ≤ j < r`, then the weighted sum
collapses to the top term `j = r`. -/
theorem primarySubspaceWeightedSum_collapse_of_rankAvg (F G : ZB) {Q r x : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hr : Γ ⊢[PRAAx] le one r)
    (hfac : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (var 0) ⟶
      ZT.eq (F.val (var 0) (Syn.shift x))
        (G.val (var 0) (Syn.shift x) * primaryRankAvg (Syn.shift Q) (var 0) (monus (Syn.shift r) (var 0))))) :
    Γ ⊢[PRAAx] ZT.eq
      (primarySubspaceWeightedSum F Q r x)
      (sign (pred r) * ZT.ofNat (r * staircase Q r) * F.val r x) := by
  refine primarySubspaceWeightedSum_collapse F hQ hr ?_
  ipra_enter [hj, hj1] with [hQ, hfac] using [ZB.subst_val, ZT.subst_eq, ZT.subst_ofNat, PTm.subst_zero]
  ipra_scope j sh Δ shifting [Q, r, x]
  have h1 : Δ ⊢[PRAAx] lt j r' ⟶ le one j ⟶
      ZT.eq (F.val j x') (G.val j x' * primaryRankAvg Q' j (monus r' j)) := by
    simpa only [j, Q', r', x', sh, Fm.subst_imp, subst_lt, subst_le, ZT.subst_eq,
      ZT.subst_mul, ZB.subst_val, subst_primaryRankAvg, PTm.subst_monus, subst_one_local,
      Syn.subst_var, Syn.inst_zero, inst_up_shift] using hfac.allE j
  have hEq := (h1.impE hj).impE hj1
  have hsub : Δ ⊢[PRAAx] le one (monus r' j) := one_le_monus_of_lt j r' hj
  have hpra0 : Δ ⊢[PRAAx] ZT.eq (primaryRankAvg Q' j (monus r' j)) (ZT.ofNat zero) :=
    primaryRankAvg_strict_block_cancellation hQ hj1 hsub
  apply ZT.derive
  change ZT.toZ Δ (F.val j x') = ZT.toZ Δ (ZT.ofNat zero)
  rw [ZT.toZ_eq hEq, ZT.toZ_mul, ZT.toZ_eq hpra0, zt_toZ_ofNat_zero]
  ring

/-- **Cleared primary `L²`-norm theorem** (`single_place_packets.md`, lines 110–114):
combining subspace-lattice collapse with `SubspaceMobius.primary_norm_cleared_identity` gives
`primarySubspaceWeightedSum F Q r x · (Q^r - 1) = r · |GL_r(𝔽_Q)|`. -/
theorem primaryL2Norm_cleared (F : ZB) {Q r x : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hr : Γ ⊢[PRAAx] le one r)
    (hvan : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le one (var 0) ⟶
      ZT.eq (F.val (var 0) (Syn.shift x)) (ZT.ofNat zero)))
    (htop : Γ ⊢[PRAAx] ZT.eq (F.val r x) (primaryWeight Q r)) :
    Γ ⊢[PRAAx] ZT.eq
      (primarySubspaceWeightedSum F Q r x * ZT.ofNat (monus (pw Q r) one))
      (ZT.ofNat (r * glOrder Q r)) := by
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_eq (primarySubspaceWeightedSum_collapse F hQ hr hvan),
    ZT.toZ_mul, ZT.toZ_eq htop, ← ZT.toZ_mul, ← ZT.toZ_mul,
    ZT.toZ_eq (primary_norm_cleared_identity hQ hr)]

/-! ## Section 3: Split-row and split-column strict-block annihilation -/

/-- Any split row (`j₁ < j₂ < c` with `a_{i, j₁} ≥ 1` and `a_{i, j₂} ≥ 1`) has strictly
positive off-diagonal block area `rowOffDiag A c i x ≥ 1`. -/
theorem splitRow_offDiag_pos (A : PTm 2) {c i x j₁ j₂ : PTm n}
    (h12 : Γ ⊢[PRAAx] lt j₁ j₂) (h2c : Γ ⊢[PRAAx] lt j₂ c)
    (h1 : Γ ⊢[PRAAx] le one (cellVal A i j₁ x))
    (h2 : Γ ⊢[PRAAx] le one (cellVal A i j₂ x)) :
    Γ ⊢[PRAAx] le one (rowOffDiag A c i x) := by
  have hprod : Γ ⊢[PRAAx] le one (cellVal A i j₁ x * cellVal A i j₂ x) := Common.one_le_mul (cellVal A i j₁ x) (cellVal A i j₂ x) h1 h2
  have hge : Γ ⊢[PRAAx] le (cellVal A i j₁ x * cellVal A i j₂ x) (rowOffDiag A c i x) :=
    vecOffDiag_ge_of_pair A h12 h2c
  exact le_trans hprod hge

/-- Dual of `splitRow_offDiag_pos`: any split column (`i₁ < i₂ < r` with `a_{i₁, j} ≥ 1` and
`a_{i₂, j} ≥ 1`) has strictly positive off-diagonal block area `colOffDiag A r j x ≥ 1`. -/
theorem splitCol_offDiag_pos (A : PTm 2) {r j x i₁ i₂ : PTm n}
    (h12 : Γ ⊢[PRAAx] lt i₁ i₂) (h2r : Γ ⊢[PRAAx] lt i₂ r)
    (h1 : Γ ⊢[PRAAx] le one (cellVal A i₁ j x))
    (h2 : Γ ⊢[PRAAx] le one (cellVal A i₂ j x)) :
    Γ ⊢[PRAAx] le one (colOffDiag A r j x) := by
  have ht1 : Γ ⊢[PRAAx] le one (inst2 (transposeCell A) i₁ (pairT j x)) :=
    le_congr (.eqRefl one) (transposeCell_at A i₁ j x).eqSymm h1
  have ht2 : Γ ⊢[PRAAx] le one (inst2 (transposeCell A) i₂ (pairT j x)) :=
    le_congr (.eqRefl one) (transposeCell_at A i₂ j x).eqSymm h2
  exact splitRow_offDiag_pos (transposeCell A) h12 h2r ht1 ht2

/-- For a split row (`j₁ < j₂ < c`, `a_{i, j₁} ≥ 1`, `a_{i, j₂} ≥ 1`), both the initial segment
sum `j_init = ∑_{j < j₂} a_{i, j}` and the final segment sum `c_tail = rowSum ∸ j_init` are `≥ 1`. -/
theorem splitRow_prefix_suffix_pos (A : PTm 2) {c i x j₁ j₂ : PTm n}
    (h12 : Γ ⊢[PRAAx] lt j₁ j₂) (h2c : Γ ⊢[PRAAx] lt j₂ c)
    (h1 : Γ ⊢[PRAAx] le one (cellVal A i j₁ x))
    (h2 : Γ ⊢[PRAAx] le one (cellVal A i j₂ x)) :
    Γ ⊢[PRAAx]
      le one (vecSum A j₂ (pairT i x)) ⋏
      le one (monus (rowSum A c i x) (vecSum A j₂ (pairT i x))) := by
  have hpre : Γ ⊢[PRAAx] le one (vecSum A j₂ (pairT i x)) :=
    le_trans h1 (term_le_sum A h12)
  have hsum_le : Γ ⊢[PRAAx] le (vecSum A (succ j₂) (pairT i x)) (rowSum A c i x) := by
    have hsp := SumTactics.sum_split_of_le A h2c (x := pairT i x)
    exact le_of_eq_add hsp
  have hsucc : Γ ⊢[PRAAx] vecSum A (succ j₂) (pairT i x) ≐
      vecSum A j₂ (pairT i x) + cellVal A i j₂ x :=
    sum_succ A j₂ (pairT i x)
  have hlt : Γ ⊢[PRAAx] lt (vecSum A j₂ (pairT i x)) (rowSum A c i x) := by
    have h1' : Γ ⊢[PRAAx] le (succ (vecSum A j₂ (pairT i x)))
        (vecSum A j₂ (pairT i x) + cellVal A i j₂ x) :=
      le_congr (by ipra_ring : Γ ⊢[PRAAx] vecSum A j₂ (pairT i x) + one ≐ succ (vecSum A j₂ (pairT i x)))
        (.eqRefl _) (add_le_add_left (vecSum A j₂ (pairT i x)) h2)
    exact le_trans h1' (le_congr hsucc (.eqRefl _) hsum_le)
  exact .andI hpre (one_le_monus_of_lt _ _ hlt)

/-- **Split-row strict-block annihilation** (`single_place_packets.md`, lines 185–186):
holding all other blocks fixed, the rectangular block between the initial segment `[0, j₂)` and
the final segment `[j₂, c)` of a split row cancels identically via `primaryRankAvg`. -/
theorem splitRow_strict_block_annihilation (A : PTm 2) {Q c i x j₁ j₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (h12 : Γ ⊢[PRAAx] lt j₁ j₂) (h2c : Γ ⊢[PRAAx] lt j₂ c)
    (h1 : Γ ⊢[PRAAx] le one (cellVal A i j₁ x))
    (h2 : Γ ⊢[PRAAx] le one (cellVal A i j₂ x)) :
    Γ ⊢[PRAAx] ZT.eq
      (primaryRankAvg Q (vecSum A j₂ (pairT i x))
        (monus (rowSum A c i x) (vecSum A j₂ (pairT i x))))
      (ZT.ofNat zero) := by
  have hpos := splitRow_prefix_suffix_pos A h12 h2c h1 h2
  exact primaryRankAvg_strict_block_cancellation hQ hpos.andE₁ hpos.andE₂

/-- **Split-column strict-block annihilation** (`single_place_packets.md`, line 186):
dual of `splitRow_strict_block_annihilation` for a split column `i₁ < i₂ < r`. -/
theorem splitCol_strict_block_annihilation (A : PTm 2) {Q r j x i₁ i₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] le two Q)
    (h12 : Γ ⊢[PRAAx] lt i₁ i₂) (h2r : Γ ⊢[PRAAx] lt i₂ r)
    (h1 : Γ ⊢[PRAAx] le one (cellVal A i₁ j x))
    (h2 : Γ ⊢[PRAAx] le one (cellVal A i₂ j x)) :
    Γ ⊢[PRAAx] ZT.eq
      (primaryRankAvg Q (vecSum (transposeCell A) i₂ (pairT j x))
        (monus (colSum A r j x) (vecSum (transposeCell A) i₂ (pairT j x))))
      (ZT.ofNat zero) := by
  have ht1 : Γ ⊢[PRAAx] le one (inst2 (transposeCell A) i₁ (pairT j x)) :=
    le_congr (.eqRefl one) (transposeCell_at A i₁ j x).eqSymm h1
  have ht2 : Γ ⊢[PRAAx] le one (inst2 (transposeCell A) i₂ (pairT j x)) :=
    le_congr (.eqRefl one) (transposeCell_at A i₂ j x).eqSymm h2
  exact splitRow_strict_block_annihilation (transposeCell A) hQ h12 h2r ht1 ht2

/-- Any signed product `∏_{k < r} f(k, z)` whose `i`-th factor (`i < r`) pulls out the
split-row `primaryRankAvg` factor vanishes identically. -/
theorem splitRow_kills_zprod (f : ZB) (M : PTm 2)
    {Q r c i x j₁ j₂ z : PTm n} (W : ZT n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hi : Γ ⊢[PRAAx] lt i r)
    (h12 : Γ ⊢[PRAAx] lt j₁ j₂) (h2c : Γ ⊢[PRAAx] lt j₂ c)
    (h1 : Γ ⊢[PRAAx] le one (cellVal M i j₁ x))
    (h2 : Γ ⊢[PRAAx] le one (cellVal M i j₂ x))
    (hfac : Γ ⊢[PRAAx] ZT.eq (f.val i z)
      (W * primaryRankAvg Q (vecSum M j₂ (pairT i x))
        (monus (rowSum M c i x) (vecSum M j₂ (pairT i x))))) :
    Γ ⊢[PRAAx] ZT.eq (zprod f r z) (ZT.ofNat zero) := by
  have hfi : Γ ⊢[PRAAx] ZT.eq (f.val i z) (ZT.ofNat zero) := by
    apply ZT.derive
    rw [ZT.toZ_eq hfac, ZT.toZ_mul,
      ZT.toZ_eq (splitRow_strict_block_annihilation M hQ h12 h2c h1 h2),
      zt_toZ_ofNat_zero]
    ring
  exact zprod_zero_of_zero_factor f hi hfi

/-- Dual of `splitRow_kills_zprod`: any signed product `∏_{k < c} f(k, z)` whose `j`-th factor
(`j < c`) pulls out a split-column `primaryRankAvg` factor vanishes identically. -/
theorem splitCol_kills_zprod (f : ZB) (M : PTm 2)
    {Q r c j x i₁ i₂ z : PTm n} (W : ZT n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hj : Γ ⊢[PRAAx] lt j c)
    (h12 : Γ ⊢[PRAAx] lt i₁ i₂) (h2r : Γ ⊢[PRAAx] lt i₂ r)
    (h1 : Γ ⊢[PRAAx] le one (cellVal M i₁ j x))
    (h2 : Γ ⊢[PRAAx] le one (cellVal M i₂ j x))
    (hfac : Γ ⊢[PRAAx] ZT.eq (f.val j z)
      (W * primaryRankAvg Q (vecSum (transposeCell M) i₂ (pairT j x))
        (monus (colSum M r j x) (vecSum (transposeCell M) i₂ (pairT j x))))) :
    Γ ⊢[PRAAx] ZT.eq (zprod f c z) (ZT.ofNat zero) := by
  have hfj : Γ ⊢[PRAAx] ZT.eq (f.val j z) (ZT.ofNat zero) := by
    apply ZT.derive
    rw [ZT.toZ_eq hfac, ZT.toZ_mul,
      ZT.toZ_eq (splitCol_strict_block_annihilation M hQ h12 h2r h1 h2),
      zt_toZ_ofNat_zero]
    ring
  exact zprod_zero_of_zero_factor f hj hfj

/-! ## Section 4: Squarefree diagonal survival and multi-factor cleared primary-norm product -/

/-- **Squarefree diagonal survival** (`single_place_packets.md`, lines 187–194):
any unsplit `r × r` contingency array matching a squarefree label list `(L, z)` to itself
forces all off-diagonal cells to vanish (`TwoFlagMatching.squarefree_self_matching_id`) and
hence collapses the two-flag stabilizer to the parabolic stabilizer
(`TwoFlagStabilizer.twoFlag_diagonal_stabilizer`). -/
theorem squarefree_self_matching_stabilizer (A L : PTm 2) {Q r x z : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hrows : Γ ⊢[PRAAx] unsplitRows A r r x)
    (hcols : Γ ⊢[PRAAx] unsplitCols A r r x)
    (hcompat : Γ ⊢[PRAAx] labelCompat (rowMatchBody A) L L r (pairT r x) z z)
    (hsqf : Γ ⊢[PRAAx] boundedInjective L r z) :
    Γ ⊢[PRAAx]
      (rowUpperArea A r r x ≐ zero) ⋏
      (colUpperArea A r r x ≐ zero) ⋏
      (invUpperArea A r r x ≐ zero) ⋏
      (domUpperArea A r r x ≐ upperArea (rowSumBody A) r (pairT r x)) ⋏
      (twoFlagStabOrder A Q r r x ≐ parabolicStabOrder (rowSumBody A) Q r (pairT r x)) := by
  refine twoFlag_diagonal_stabilizer A hQ ?_
  ipra_enter [hi] with [hrows, hcols, hcompat, hsqf] using [subst_cellVal]
  ipra_scope i sh Δi shifting [r, x, z]
  have hid := squarefree_self_matching_id A L hrows hcols hcompat hsqf hi
  have hoff := hid.andE₂.andE₂.andE₂.andE₂
  ipra_enter [hj, hne] with [hoff] using [subst_cellVal]
  ipra_scope j shj Δj shifting [r', x', i]
  have hinst2_eq : Syn.inst (var 0 : PTm (n + 2)) 2 = Syn.shift (var 0 : PTm (n + 1)) := by
    simp [Syn.inst, Syn.shift]
  have h0 : Δj ⊢[PRAAx] lt j r'' ⟶ neg (j ≐ i') ⟶ cellVal A i' j x'' ≐ zero := by
    have h0' := hoff.allE j
    have h0'' : (neg (var 1 ≐ var 0) :: lt (var 0) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) r)) ::
        lt (var 1) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) r)) ::
        List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
        lt j r'' ⟶ neg (j ≐ i') ⟶ cellVal A i' j x'' ≐ zero := by
      simpa only [j, r'', x'', i', shj, r', x', i, sh, Syn.shift, Fm.subst_imp, Fm.subst_eq, subst_lt,
        subst_neg, subst_cellVal, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, inst_up_shift, hinst2_eq] using h0'
    simpa only [Δj, Δi, r', x', i, shj, sh, List.map_cons, List.map_map, Syn.shift] using h0''
  have hne' : Δj ⊢[PRAAx] neg (j ≐ i') :=
    .impI (hne.wk.impE Prf.hyp0.eqSymm)
  exact (h0.impE hj).impE hne'

/-- **Multi-factor cleared primary-norm product** (`single_place_packets.md`, lines 187–194):
given `s` factors with base `Q_i = inst2 Qb i x ≥ 2` and multiplicity `r_i = inst2 Rb i x ≥ 1`
for all `i < s`,
`(∏_{i < s} (-1)^{r_i - 1} r_i Q_i^{\binom{r_i}{2}} a_{r_i}(Q_i)) · (∏_{i < s} (Q_i^{r_i} - 1))
  = ∏_{i < s} (r_i |GL_{r_i}(𝔽_{Q_i})|)`. -/
theorem multiFactor_primary_norm_cleared (Qb Rb : PTm 2) {s x : PTm n}
    (hQ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le two (inst2 Qb (var 0) (Syn.shift x))))
    (hr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le one (inst2 Rb (var 0) (Syn.shift x)))) :
    let lhsBody : ZB :=
      let Qi := inst2 Qb (var 0) (var 1)
      let ri := inst2 Rb (var 0) (var 1)
      let v := sign (pred ri) * ZT.ofNat (ri * staircase Qi ri) * primaryWeight Qi ri
      ⟨v.pos, v.neg⟩
    let denBody : PTm 2 :=
      let Qi := inst2 Qb (var 0) (var 1)
      let ri := inst2 Rb (var 0) (var 1)
      monus (pw Qi ri) one
    let rhsBody : PTm 2 :=
      let Qi := inst2 Qb (var 0) (var 1)
      let ri := inst2 Rb (var 0) (var 1)
      ri * glOrder Qi ri
    Γ ⊢[PRAAx] ZT.eq
      (zprod lhsBody s x * ZT.ofNat (ap2 (prodF denBody) s x))
      (ZT.ofNat (ap2 (prodF rhsBody) s x)) := by
  intro lhsBody denBody rhsBody
  let prodBody : ZB :=
    let v := lhsBody.val (var 0) (var 1) * (ZB.ofNat denBody).val (var 0) (var 1)
    ⟨v.pos, v.neg⟩
  have hdist := zprod_mul_distrib (Γ := Γ) lhsBody (ZB.ofNat denBody) s x
  have hden := zprod_ofNat_eq_prod (Γ := Γ) denBody s x
  have hrhs := zprod_ofNat_eq_prod (Γ := Γ) rhsBody s x
  have hext : Γ ⊢[PRAAx] ZT.eq (zprod prodBody s x) (zprod (ZB.ofNat rhsBody) s x) := by
    refine zprod_ext prodBody (ZB.ofNat rhsBody) ?_
    ipra_enter [hi] with [hQ, hr] using [ZB.subst_val, ZT.subst_eq]
    let Δ := lt (var 0) (Syn.subst (fun i => var i.succ) s) :: List.map Fm.shift Γ
    have htwo_s : Syn.subst (Syn.inst (var 0 : PTm (n + 1))) (two : PTm (n + 2)) = two := by
      simp only [two, PTm.subst_succ, PTm.subst_zero]
    have hQi : Δ ⊢[PRAAx] le two (inst2 Qb (var 0) (Syn.shift x)) := by
      have h0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift s) ⟶ le two (inst2 Qb (var 0) (Syn.shift x)) := by
        simpa only [Fm.subst_imp, subst_lt, subst_le, subst_inst2, Syn.subst_var,
          Syn.inst_zero, inst_up_shift, htwo_s] using hQ.allE (var 0)
      exact h0.impE hi
    have hri : Δ ⊢[PRAAx] le one (inst2 Rb (var 0) (Syn.shift x)) := by
      have h0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift s) ⟶ le one (inst2 Rb (var 0) (Syn.shift x)) := by
        simpa only [Fm.subst_imp, subst_lt, subst_le, subst_inst2, Syn.subst_var,
          Syn.inst_zero, inst_up_shift, subst_one_local] using hr.allE (var 0)
      exact h0.impE hi
    have hid := primary_norm_cleared_identity hQi hri
    apply ZT.derive
    have hlhs_val : ZT.toZ Δ (prodBody.val (var 0) (Syn.shift x)) =
        ZT.toZ Δ (sign (pred (inst2 Rb (var 0) (Syn.shift x))) *
          ZT.ofNat (inst2 Rb (var 0) (Syn.shift x) *
            staircase (inst2 Qb (var 0) (Syn.shift x)) (inst2 Rb (var 0) (Syn.shift x))) *
          primaryWeight (inst2 Qb (var 0) (Syn.shift x)) (inst2 Rb (var 0) (Syn.shift x)) *
          ZT.ofNat (monus (pw (inst2 Qb (var 0) (Syn.shift x)) (inst2 Rb (var 0) (Syn.shift x))) one)) := by
      rw [ZB.val]; dsimp only [prodBody]
      change ZT.toZ Δ (ZT.subst ![var 0, Syn.shift x]
        (lhsBody.val (var 0) (var 1) * (ZB.ofNat denBody).val (var 0) (var 1))) = _
      simp only [ZT.subst_mul, ZB.subst_val, Syn.subst_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, ZT.toZ_mul]
      rw [ZB.val]; dsimp only [lhsBody]
      change ZT.toZ Δ (ZT.subst ![var 0, Syn.shift x]
        (sign (pred (inst2 Rb (var 0) (var 1))) *
          ZT.ofNat (inst2 Rb (var 0) (var 1) *
            staircase (inst2 Qb (var 0) (var 1)) (inst2 Rb (var 0) (var 1))) *
          primaryWeight (inst2 Qb (var 0) (var 1)) (inst2 Rb (var 0) (var 1)))) *
        ZT.toZ Δ ((ZB.ofNat denBody).val (var 0) (Syn.shift x)) = _
      simp only [ZT.subst_mul, subst_sign, PTm.subst_pred, ZT.subst_ofNat, PTm.subst_mul,
        subst_staircase, subst_primaryWeight, subst_inst2, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hd_val : ZT.toZ Δ ((ZB.ofNat denBody).val (var 0) (Syn.shift x)) =
          ZT.toZ Δ (ZT.ofNat (monus (pw (inst2 Qb (var 0) (Syn.shift x)) (inst2 Rb (var 0) (Syn.shift x))) one)) := by
        simp only [ZB.val, ZB.ofNat, ZT.ofNat, ZT.toZ, denBody, inst2, PTm.subst_monus,
          subst_pw_local, subst_one_local, PTm.subst_zero]
        have hQb : Syn.subst ![var 0, Syn.shift x] (Syn.subst ![var 0, var 1] Qb) =
            Syn.subst ![var 0, Syn.shift x] Qb := by
          rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> rfl
        have hRb : Syn.subst ![var 0, Syn.shift x] (Syn.subst ![var 0, var 1] Rb) =
            Syn.subst ![var 0, Syn.shift x] Rb := by
          rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> rfl
        rw [hQb, hRb]
      rw [hd_val, ZT.toZ_mul, ZT.toZ_mul]
    have hrhs_val : ZT.toZ Δ ((ZB.ofNat rhsBody).val (var 0) (Syn.shift x)) =
        ZT.toZ Δ (ZT.ofNat (inst2 Rb (var 0) (Syn.shift x) *
          glOrder (inst2 Qb (var 0) (Syn.shift x)) (inst2 Rb (var 0) (Syn.shift x)))) := by
      simp only [ZB.val, ZB.ofNat, ZT.ofNat, ZT.toZ, rhsBody, inst2, PTm.subst_mul,
        subst_glOrder_local, PTm.subst_zero]
      have hQb : Syn.subst ![var 0, Syn.shift x] (Syn.subst ![var 0, var 1] Qb) =
          Syn.subst ![var 0, Syn.shift x] Qb := by
        rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> rfl
      have hRb : Syn.subst ![var 0, Syn.shift x] (Syn.subst ![var 0, var 1] Rb) =
          Syn.subst ![var 0, Syn.shift x] Rb := by
        rw [Syn.subst_subst]; congr 1; funext i; fin_cases i <;> rfl
      rw [hQb, hRb]
    dsimp only [Δ, Syn.shift] at hlhs_val hrhs_val hid
    rw [hlhs_val, hrhs_val, ZT.toZ_eq hid]
  apply ZT.derive
  rw [ZT.toZ_mul, ← ZT.toZ_eq hden, ← ZT.toZ_mul, ← ZT.toZ_eq hdist,
    ZT.toZ_eq hext, ZT.toZ_eq hrhs]

end LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction

#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.zsum_eq_single_of_vanish
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.zprod_zero_of_zero_factor
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.zprod_mul_distrib
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.zprod_ofNat_eq_prod
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.primarySubspaceWeightedBody_at
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.primarySubspaceWeightedSum_collapse
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.primarySubspaceWeightedSum_collapse_of_rankAvg
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.primaryL2Norm_cleared
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.splitRow_offDiag_pos
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.splitCol_offDiag_pos
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.splitRow_prefix_suffix_pos
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.splitRow_strict_block_annihilation
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.splitCol_strict_block_annihilation
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.splitRow_kills_zprod
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.splitCol_kills_zprod
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.squarefree_self_matching_stabilizer
#print axioms LeanProofs.IPRA.Combinatorics.PrimaryFlagContraction.multiFactor_primary_norm_cleared
