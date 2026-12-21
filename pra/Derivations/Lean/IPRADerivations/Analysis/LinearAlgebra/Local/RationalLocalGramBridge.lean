import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLifting
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization
import IPRADerivations.Core.IntegerEquality

/-!
# `p`-Local Row-Menu, Fixed-Gain Stack, Dominance, Cholesky, and Multilevel Gram Determinant Bridges

General `p`-local linear algebra theorems (outside `GRH/`) connecting the entire
`Analysis/LinearAlgebra/Local/` stack (`filtered_stack_gram_floor`, `fixedGainStackMat_val_eq`,
`single_block_dominance`, `filteredCost_metric_change_invariance`,
`symmetric_cholesky_metricTransform_invariance`, `rowLatticeVal_vcat_drop_ge_layer`) to arbitrary
nonsingular square bases `B` (`m × m` with `u + c ≐ m`) and Gram determinants
`Q = det (gramMatrix H B m)`:

- `gram_value_eq_hcat_subMat`: for any `B` with `u + c ≐ m`, splitting `B` via `subMat` into
  `[Y | Z]` preserves `value p (determinant (gramMatrix H B m) m)` identically;
- `gram_floor_of_filtered_gain` & `gram_floor_of_row_menu`: `v_p(det(Bᵀ H B))` lower bound
  directly from any rectangular full-column-rank row menu `T : M × m` and filtered row/carry
  cost bounds (no manual square `D_p, V_p` required);
- `gram_floor_of_fixed_gain_stack`: Gram determinant lower bound from `fixedGainStackMat` (`J_k(T)`);
- `gram_floor_of_single_block_dominance`: Gram determinant lower bound from a single embedded block
  `T_xi = E · T_all` with integral quadratic form `T_xiᵀ G T_xi` (`lm:eq:dominance`);
- `filteredCarryCost_mul_right_inv` & `filteredStackGain_metric_invariance`: full invariance of
  `filteredCarryCost` and `v_p(det H) + 2 · filteredStackGain` under arbitrary nonsingular target
  coordinate transforms `E` (`T ↦ T E`, `Y ↦ E⁻¹ Y`, `Z ↦ E⁻¹ Z`, `H ↦ Eᵀ H E`);
- `gram_floor_of_cholesky_diag_metric` & `gram_floor_of_cholesky_transformed_menu`: Cholesky-diagonalized
  Gram lower bounds when `scaledFactor H m` is `p`-integral;
- `gram_floor_of_multilevel_lift`: multilevel layer-spanning colength drop (`rowLatticeVal_vcat_drop_ge_layer`)
  plugged directly into the Gram determinant lower bound.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalGramBridge

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix gram_matrix_nonzero gram_matrix_value)
open RationalSymmetricFactorization (symmetric positivePivots scaledFactor pivotWeight
  symmetric_positive_nonzero)
open RationalGramDiagonal (metric)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (identityMat integralRect integralRect_congr_matEq wellFormedRect_matMul
  matEq matEq_symm matEq_trans matMul matMul_replace_left matMul_replace_right
  matMul_inverse_pair_left determinant_congr_matEq)
open RationalBlockMatrices (subMat subst_subMat hcatMat subst_hcatMat vcatMat subst_vcatMat)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio subst_ratio congr_value)
open RationalPrimeValuationOrder (zle_refl zle_trans zle_congr)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left
  ratSmithInv ratSmithInv_mul_right localSmithInv)
open RationalLocalLattice (rowLatticeVal subst_rowLatticeVal hasFullColRank subst_hasFullColRank
  auxClearCost filteredRowCost subst_filteredRowCost filteredRowBasisCoord
  filteredRowBasis filteredRowBasisCoord_integral filteredRowBasis_eq_coord_T
  filteredRowBasis_clears_aux filteredRowBasis_universal_factor)
open RationalLocalOptimalCarry (filteredCost_metric_change_invariance_auto
  single_block_dominance filteredCarryCost subst_filteredCarryCost filteredStackGain
  filtered_stack_gram_floor)
open RationalLocalDefect (fixedGainStackMat subst_fixedGainStackMat fixedGainStackMat_val_eq
  matEq_hcat_subMat)
open RationalLocalExceptional (pDivRect)
open RationalLocalLifting (rowLatticeVal_vcat_drop_ge_layer symmetric_cholesky_det_shift
  symmetric_cholesky_metricTransform_invariance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Dimension-Transport Helpers -/

private theorem det_gram_congr_dim {H B m1 m2 : PTm n} (hm : Γ ⊢[PRAAx] m1 ≐ m2) :
    Γ ⊢[PRAAx] determinant (gramMatrix H B m1) m1 ≐ determinant (gramMatrix H B m2) m2 := by
  ipra_congr (determinant (gramMatrix (var 0) (var 1) (var 2)) (var 2) : PTm 3)
    with [.eqRefl H, .eqRefl B, hm] using [subst_determinant, subst_gramMatrix]

private theorem det_congr_dim {A m1 m2 : PTm n} (hm : Γ ⊢[PRAAx] m1 ≐ m2) :
    Γ ⊢[PRAAx] determinant A m1 ≐ determinant A m2 := by
  ipra_congr (determinant (var 0) (var 1) : PTm 2)
    with [.eqRefl A, hm] using [subst_determinant]

private theorem value_det_congr_dim {p A m1 m2 : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] m1 ≐ m2) (hA : Γ ⊢[PRAAx] nonzero (determinant A m2)) :
    Γ ⊢[PRAAx] nonzero (determinant A m1) ⋏
      ZT.eq (value p (determinant A m1)) (value p (determinant A m2)) :=
  congr_value p (determinant A m1) (determinant A m2) hp hA
    (rationalEq_of_eq (det_congr_dim hm))

private theorem hasFullColRank_congr_dim {p T M m1 m2 : PTm n} (hm : Γ ⊢[PRAAx] m1 ≐ m2)
    (hr : Γ ⊢[PRAAx] hasFullColRank p T M m1) :
    Γ ⊢[PRAAx] hasFullColRank p T M m2 := by
  ipra_eqSubsts (hasFullColRank (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
    with [.eqRefl p, .eqRefl T, .eqRefl M, hm] from hr using [subst_hasFullColRank]

private theorem rowLatticeVal_congr_args {p T1 T2 M1 M2 m1 m2 : PTm n}
    (hT : Γ ⊢[PRAAx] T1 ≐ T2) (hM : Γ ⊢[PRAAx] M1 ≐ M2) (hm : Γ ⊢[PRAAx] m1 ≐ m2) :
    Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p T1 M1 m1) (rowLatticeVal p T2 M2 m2) := by
  let σ1 : Fin 4 → PTm n := fun i => match i.1 with | 0 => p | 1 => T1 | 2 => M1 | _ => m1
  let σ2 : Fin 4 → PTm n := fun i => match i.1 with | 0 => p | 1 => T2 | 2 => M2 | _ => m2
  have hσ : ∀ i : Fin 4, Γ ⊢[PRAAx] σ1 i ≐ σ2 i := by
    intro i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | exact .eqRefl p | exact hT | exact hM | exact hm
  have h1 : ZT.subst σ1 (rowLatticeVal (var 0) (var 1) (var 2) (var 3)) = rowLatticeVal p T1 M1 m1 := by
    have h := subst_rowLatticeVal σ1 (var 0) (var 1) (var 2) (var 3)
    rw [Syn.subst_var, Syn.subst_var, Syn.subst_var, Syn.subst_var] at h
    exact h
  have h2 : ZT.subst σ2 (rowLatticeVal (var 0) (var 1) (var 2) (var 3)) = rowLatticeVal p T2 M2 m2 := by
    have h := subst_rowLatticeVal σ2 (var 0) (var 1) (var 2) (var 3)
    rw [Syn.subst_var, Syn.subst_var, Syn.subst_var, Syn.subst_var] at h
    exact h
  have hpv : Γ ⊢[PRAAx] (rowLatticeVal p T1 M1 m1).pos ≐ (rowLatticeVal p T2 M2 m2).pos := by
    have hp1 : Syn.subst σ1 (rowLatticeVal (var 0) (var 1) (var 2) (var 3)).pos = (rowLatticeVal p T1 M1 m1).pos :=
      congrArg ZT.pos h1
    have hp2 : Syn.subst σ2 (rowLatticeVal (var 0) (var 1) (var 2) (var 3)).pos = (rowLatticeVal p T2 M2 m2).pos :=
      congrArg ZT.pos h2
    rw [← hp1, ← hp2]
    exact Prf.eqCongr (rowLatticeVal (var 0) (var 1) (var 2) (var 3)).pos hσ
  have hnv : Γ ⊢[PRAAx] (rowLatticeVal p T1 M1 m1).neg ≐ (rowLatticeVal p T2 M2 m2).neg := by
    have hn1 : Syn.subst σ1 (rowLatticeVal (var 0) (var 1) (var 2) (var 3)).neg = (rowLatticeVal p T1 M1 m1).neg :=
      congrArg ZT.neg h1
    have hn2 : Syn.subst σ2 (rowLatticeVal (var 0) (var 1) (var 2) (var 3)).neg = (rowLatticeVal p T2 M2 m2).neg :=
      congrArg ZT.neg h2
    rw [← hn1, ← hn2]
    exact Prf.eqCongr (rowLatticeVal (var 0) (var 1) (var 2) (var 3)).neg hσ
  exact ZT.derive (by simp only [ZT.toZ, natEq hpv, natEq hnv])

private theorem filteredRowCost_congr_args {p T Z1 Z2 M m1 m2 c : PTm n}
    (hZ : Γ ⊢[PRAAx] Z1 ≐ Z2) (hm : Γ ⊢[PRAAx] m1 ≐ m2) :
    Γ ⊢[PRAAx] ZT.eq (filteredRowCost p T Z1 M m1 c) (filteredRowCost p T Z2 M m2 c) := by
  let σ1 : Fin 6 → PTm n := fun i => match i.1 with | 0 => p | 1 => T | 2 => Z1 | 3 => M | 4 => m1 | _ => c
  let σ2 : Fin 6 → PTm n := fun i => match i.1 with | 0 => p | 1 => T | 2 => Z2 | 3 => M | 4 => m2 | _ => c
  have hσ : ∀ i : Fin 6, Γ ⊢[PRAAx] σ1 i ≐ σ2 i := by
    intro i; rcases i with ⟨_ | _ | _ | _ | _ | _, hi⟩ <;> first | exact .eqRefl _ | exact hZ | exact hm
  have h1 : ZT.subst σ1 (filteredRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) =
      filteredRowCost p T Z1 M m1 c := by
    have h := subst_filteredRowCost σ1 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    rw [Syn.subst_var, Syn.subst_var, Syn.subst_var, Syn.subst_var, Syn.subst_var, Syn.subst_var] at h
    exact h
  have h2 : ZT.subst σ2 (filteredRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) =
      filteredRowCost p T Z2 M m2 c := by
    have h := subst_filteredRowCost σ2 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    rw [Syn.subst_var, Syn.subst_var, Syn.subst_var, Syn.subst_var, Syn.subst_var, Syn.subst_var] at h
    exact h
  have hpv : Γ ⊢[PRAAx] (filteredRowCost p T Z1 M m1 c).pos ≐ (filteredRowCost p T Z2 M m2 c).pos := by
    have hp1 : Syn.subst σ1 (filteredRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).pos =
        (filteredRowCost p T Z1 M m1 c).pos := congrArg ZT.pos h1
    have hp2 : Syn.subst σ2 (filteredRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).pos =
        (filteredRowCost p T Z2 M m2 c).pos := congrArg ZT.pos h2
    rw [← hp1, ← hp2]
    exact Prf.eqCongr (filteredRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).pos hσ
  have hnv : Γ ⊢[PRAAx] (filteredRowCost p T Z1 M m1 c).neg ≐ (filteredRowCost p T Z2 M m2 c).neg := by
    have hn1 : Syn.subst σ1 (filteredRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).neg =
        (filteredRowCost p T Z1 M m1 c).neg := congrArg ZT.neg h1
    have hn2 : Syn.subst σ2 (filteredRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).neg =
        (filteredRowCost p T Z2 M m2 c).neg := congrArg ZT.neg h2
    rw [← hn1, ← hn2]
    exact Prf.eqCongr (filteredRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).neg hσ
  exact ZT.derive (by simp only [ZT.toZ, natEq hpv, natEq hnv])

private theorem filteredCarryCost_congr_YZ {p T Y1 Y2 Z1 Z2 M u c : PTm n} {k : ZT n}
    (hY : Γ ⊢[PRAAx] Y1 ≐ Y2) (hZ : Γ ⊢[PRAAx] Z1 ≐ Z2) :
    Γ ⊢[PRAAx] filteredCarryCost p T Y1 Z1 M u c k ≐ filteredCarryCost p T Y2 Z2 M u c k := by
  ipra_congr (filteredCarryCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      ⟨var 7, var 8⟩ : PTm 9)
    with [.eqRefl p, .eqRefl T, hY, hZ, .eqRefl M, .eqRefl u, .eqRefl c, .eqRefl k.pos, .eqRefl k.neg]
    using [subst_filteredCarryCost, ZT.subst]

private theorem filteredStackGain_congr_YZ {p T Y1 Y2 Z1 Z2 M u c : PTm n} {k : ZT n}
    (hY : Γ ⊢[PRAAx] Y1 ≐ Y2) (hZ : Γ ⊢[PRAAx] Z1 ≐ Z2) :
    Γ ⊢[PRAAx] ZT.eq (filteredStackGain p T Y1 Z1 M u c k) (filteredStackGain p T Y2 Z2 M u c k) := by
  have hC := filteredCarryCost_congr_YZ (p := p) (T := T) (M := M) (u := u) (c := c) (k := k) hY hZ
  have hR := filteredRowCost_congr_args (p := p) (T := T) (M := M) (c := c) hZ (.eqRefl (u + c))
  refine ZT.derive ?_
  have eC := natEq hC
  have eR := ZT.toZ_eq hR
  dsimp only [filteredStackGain]
  simp only [ZT.toZ_sub, ZT.toZ_ofNat]
  rw [eC, eR]

private theorem two_mul_zle_cancel {a b : ZT n}
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat two * a) (ZT.ofNat two * b)) :
    Γ ⊢[PRAAx] zle a b := by
  refine zle_of_comb_two (zsl h) ?_ (nn_zsl h)
  zsimp
  simp only [two, one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
  ring

/-! ## Section 1: Splitting `B` and `p`-Local Gram Determinant Bridges -/

/-- Splitting any nonsingular square basis `B` (`(u + c) × (u + c)`) into `hcatMat Y Z`
preserves nonvanishing and exact `p`-adic valuation of `determinant (gramMatrix H B (u + c)) (u + c)`. -/
theorem gram_value_eq_hcat_subMat (p H B u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H (u + c)))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B (u + c))) :
    let N := u + c
    let Y := subMat B zero zero N u
    let Z := subMat B zero u N c
    let B' := hcatMat Y Z N u c
    Γ ⊢[PRAAx] nonzero (determinant B' N) ⋏
      nonzero (determinant (gramMatrix H B N) N) ⋏
      nonzero (determinant (gramMatrix H B' N) N) ⋏
      ZT.eq (value p (determinant B' N)) (value p (determinant B N)) ⋏
      ZT.eq (value p (determinant (gramMatrix H B' N) N))
        (value p (determinant (gramMatrix H B N) N)) := by
  intro N Y Z B'
  have hBeq : Γ ⊢[PRAAx] matEq B B' N N := matEq_hcat_subMat B N u c
  have hB' := congr_value p (determinant B' N) (determinant B N) hp hB
    (determinant_congr_matEq B' B N (matEq_symm hBeq))
  have hGB := gram_matrix_value p H B N hp hH hB
  have hGB' := gram_matrix_value p H B' N hp hH hB'.andE₁
  have hEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant (gramMatrix H B' N) N))
      (value p (determinant (gramMatrix H B N) N)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hGB'.andE₂
    have e2 := ZT.toZ_eq hGB.andE₂
    have e3 := ZT.toZ_eq hB'.andE₂
    simp only [ZT.toZ_add, ZT.toZ_mul] at e1 e2
    linear_combination e1 - e2 + ZT.toZ Γ (ZT.ofNat two) * e3
  exact .andI hB'.andE₁ (.andI hGB.andE₁ (.andI hGB'.andE₁ (.andI hB'.andE₂ hEq)))

private theorem gram_floor_of_filtered_gain_split (p H B T M u c : PTm n) (k g bnd : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hH : Γ ⊢[PRAAx] nonzero (determinant H (u + c)))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B (u + c)))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H (u + c))))
    (hbnd : Γ ⊢[PRAAx] zle bnd
      (filteredStackGain p T (subMat B zero zero (u + c) u) (subMat B zero u (u + c) c) M u c k)) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * bnd)
      (value p (determinant (gramMatrix H B (u + c)) (u + c))) := by
  let N := u + c
  let Y := subMat B zero zero N u
  let Z := subMat B zero u N c
  let B' := hcatMat Y Z N u c
  have hSplit := gram_value_eq_hcat_subMat p H B u c hp hH hB
  have hFloor := filtered_stack_gram_floor p H T Y Z M u c g k hp hNM hrank hH hSplit.andE₁ hg
  have hMon : Γ ⊢[PRAAx] zle (g + ZT.ofNat two * bnd)
      (g + ZT.ofNat two * filteredStackGain p T Y Z M u c k) := by
    ipra_zle 𝔞 two * zsl hbnd
  exact zle_trans hMon (zle_congr (ZT.eq_refl _) hSplit.andE₂.andE₂.andE₂.andE₂ hFloor)

/-- **General row-menu Gram floor (`filteredStackGain` form)**: for any dimension split `u + c ≐ m`,
full-column-rank row menu `T : M × m`, and nonsingular `H, B : m × m`, any lower bound
`bnd ≤ filteredStackGain p T Y Z M u c k` (where `Y, Z` are the left `u` and right `c` blocks of `B`)
yields `g + 2 · bnd ≤ v_p(det (gramMatrix H B m))`. -/
theorem gram_floor_of_filtered_gain (p H B T M m u c : PTm n) (k g bnd : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] u + c ≐ m)
    (hNM : Γ ⊢[PRAAx] le m M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M m)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H m)))
    (hbnd : Γ ⊢[PRAAx] zle bnd
      (filteredStackGain p T (subMat B zero zero m u) (subMat B zero u m c) M u c k)) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * bnd) (value p (determinant (gramMatrix H B m) m)) := by
  let N := u + c
  have hNM' : Γ ⊢[PRAAx] le N M := le_congr hm.eqSymm (.eqRefl M) hNM
  have hrank' : Γ ⊢[PRAAx] hasFullColRank p T M N := hasFullColRank_congr_dim hm.eqSymm hrank
  have hH' : Γ ⊢[PRAAx] nonzero (determinant H N) ⋏
      ZT.eq (value p (determinant H N)) (value p (determinant H m)) :=
    value_det_congr_dim (A := H) (m1 := N) (m2 := m) hp hm hH
  have hB' : Γ ⊢[PRAAx] nonzero (determinant B N) ⋏
      ZT.eq (value p (determinant B N)) (value p (determinant B m)) :=
    value_det_congr_dim (A := B) (m1 := N) (m2 := m) hp hm hB
  have hg' : Γ ⊢[PRAAx] zle g (value p (determinant H N)) :=
    zle_congr (ZT.eq_refl g) (ZT.eq_symm hH'.andE₂) hg
  have hbnd' : Γ ⊢[PRAAx] zle bnd
      (filteredStackGain p T (subMat B zero zero N u) (subMat B zero u N c) M u c k) := by
    have hY_eq : Γ ⊢[PRAAx] subMat B zero zero m u ≐ subMat B zero zero N u := by
      ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl B, .eqRefl zero, .eqRefl zero, hm.eqSymm, .eqRefl u] using [subst_subMat]
    have hZ_eq : Γ ⊢[PRAAx] subMat B zero u m c ≐ subMat B zero u N c := by
      ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl B, .eqRefl zero, .eqRefl u, hm.eqSymm, .eqRefl c] using [subst_subMat]
    have hYZ : Γ ⊢[PRAAx] ZT.eq
        (filteredStackGain p T (subMat B zero zero m u) (subMat B zero u m c) M u c k)
        (filteredStackGain p T (subMat B zero zero N u) (subMat B zero u N c) M u c k) :=
      filteredStackGain_congr_YZ (p := p) (T := T) (M := M) (u := u) (c := c) (k := k)
        hY_eq hZ_eq
    exact zle_congr (ZT.eq_refl bnd) hYZ hbnd
  have hCore : Γ ⊢[PRAAx] zle (g + ZT.ofNat two * bnd)
      (value p (determinant (gramMatrix H B N) N)) :=
    gram_floor_of_filtered_gain_split p H B T M u c k g bnd hp
      hNM' hrank' hH'.andE₁ hB'.andE₁ hg' hbnd'
  have hGnz : Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H B m) m) :=
    gram_matrix_nonzero hH hB
  have hGeq : Γ ⊢[PRAAx] ZT.eq
      (value p (determinant (gramMatrix H B N) N))
      (value p (determinant (gramMatrix H B m) m)) :=
    (congr_value p (determinant (gramMatrix H B N) N)
      (determinant (gramMatrix H B m) m) hp hGnz
      (rationalEq_of_eq (det_gram_congr_dim hm))).andE₂
  exact zle_congr (ZT.eq_refl (g + ZT.ofNat two * bnd)) hGeq hCore

/-- **Row-menu Gram determinant floor**: consumes separate upper bounds on `filteredRowCost` (`≤ t`)
and `filteredCarryCost` (`≤ e`) from a rectangular full-column-rank row menu `T : M × m`
(eliminating manual construction of square witnesses `D_p, V_p`). -/
theorem gram_floor_of_row_menu (p H B T M m u c : PTm n) (k e t g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] u + c ≐ m)
    (hNM : Γ ⊢[PRAAx] le m M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M m)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H m)))
    (ht : Γ ⊢[PRAAx] zle (filteredRowCost p T (subMat B zero u m c) M m c) t)
    (he : Γ ⊢[PRAAx] zle
      (ZT.ofNat (filteredCarryCost p T (subMat B zero zero m u) (subMat B zero u m c) M u c k)) e) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (ZT.ofNat u * k - e - t))
      (value p (determinant (gramMatrix H B m) m)) := by
  have ht' : Γ ⊢[PRAAx] zle
      (filteredRowCost p T (subMat B zero u m c) M (u + c) c) t :=
    zle_congr (filteredRowCost_congr_args (.eqRefl _) hm.eqSymm) (ZT.eq_refl _) ht
  have hbnd : Γ ⊢[PRAAx] zle (ZT.ofNat u * k - e - t)
      (filteredStackGain p T (subMat B zero zero m u) (subMat B zero u m c) M u c k) := by
    dsimp only [filteredStackGain]
    ipra_zle zsl he + zsl ht'
  exact gram_floor_of_filtered_gain p H B T M m u c k g (ZT.ofNat u * k - e - t)
    hp hm hNM hrank hH hB hg hbnd

/-- **Fixed-gain stack Gram determinant floor**: bounds `v_p(det (gramMatrix H B m))` via
`fixedGainStackMat` (`J_k(T)` maximal minor valuations, `rh_price.tex` §3.3.4). -/
theorem gram_floor_of_fixed_gain_stack (p H B T M m u c : PTm n) (k g bnd : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] u + c ≐ m)
    (hNM : Γ ⊢[PRAAx] le m M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M m)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H m)))
    (hJk : Γ ⊢[PRAAx] zle bnd (ZT.ofNat u * k +
      rowLatticeVal p (fixedGainStackMat p T (subMat B zero zero m u) (subMat B zero u m c) M u c k)
        (M + m) m -
      rowLatticeVal p T M m)) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * bnd) (value p (determinant (gramMatrix H B m) m)) := by
  let N := u + c
  let Y := subMat B zero zero m u
  let Z := subMat B zero u m c
  let Jk := fixedGainStackMat p T Y Z M u c k
  have hNM' : Γ ⊢[PRAAx] le N M := le_congr hm.eqSymm (.eqRefl M) hNM
  have hJkEq := (fixedGainStackMat_val_eq p T Y Z M u c k hp hNM').andE₂
  have hRowStack := rowLatticeVal_congr_args (p := p) (T1 := Jk) (T2 := Jk)
    (M1 := M + N) (M2 := M + m) (m1 := N) (m2 := m) (.eqRefl Jk) (congrAdd (.eqRefl M) hm) hm
  have hRowT := rowLatticeVal_congr_args (p := p) (T1 := T) (T2 := T) (M1 := M) (M2 := M)
    (m1 := N) (m2 := m) (.eqRefl T) (.eqRefl M) hm
  have hGain : Γ ⊢[PRAAx] zle bnd (filteredStackGain p T Y Z M u c k) := by
    refine zle_trans hJk (zle_congr ?_ hJkEq (zle_refl _))
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hRowStack
    have e2 := ZT.toZ_eq hRowT
    simp only [ZT.toZ_sub, ZT.toZ_add]
    linear_combination e1 - e2
  exact gram_floor_of_filtered_gain p H B T M m u c k g bnd hp hm hNM hrank hH hB hg hGain

/-- **Single-block dominance Gram determinant floor (`rh_price.tex` `(lm:eq:dominance)`)**:
a single embedded block `T_xi = E · T_all` with integral quadratic form `T_xiᵀ G T_xi`
certifies full column rank of `T_all` and yields the Gram determinant floor. -/
theorem gram_floor_of_single_block_dominance
    (p H B T_xi T_all E G M1 M2 m u c b : PTm n) (k e t g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] u + c ≐ m)
    (hN1 : Γ ⊢[PRAAx] le m M1)
    (hN2 : Γ ⊢[PRAAx] le m M2)
    (hE : Γ ⊢[PRAAx] integralRect p E M1 M2)
    (heq : Γ ⊢[PRAAx] matEq T_xi (matMul E T_all M1 M2 m) M1 m)
    (hG : Γ ⊢[PRAAx] integralRect p G M1 M1)
    (hdet : Γ ⊢[PRAAx] nonzero
      (determinant (matMul (matMul (transpose T_xi M1 m) G m M1 M1) T_xi m M1 m) m))
    (hTZ : Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p b zero) (matMul T_xi (subMat B zero u m c) M1 m c) M1 c) M1 c)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H m)))
    (he : Γ ⊢[PRAAx] zle
      (ZT.ofNat (filteredCarryCost p T_all (subMat B zero zero m u) (subMat B zero u m c) M2 u c k)) e)
    (hDom : Γ ⊢[PRAAx] zle
      (value p (determinant (matMul (matMul (transpose T_xi M1 m) G m M1 M1) T_xi m M1 m) m) +
        ZT.ofNat two * ZT.ofNat (c * b))
      (ZT.ofNat two * t)) :
    Γ ⊢[PRAAx] hasFullColRank p T_all M2 m ⋏
      zle (g + ZT.ofNat two * (ZT.ofNat u * k - e - t))
        (value p (determinant (gramMatrix H B m) m)) := by
  let Z := subMat B zero u m c
  have hSBD := single_block_dominance p T_xi T_all E G Z M1 M2 m c b hp hN1 hN2 hE heq hG hdet hTZ
  have ht2 : Γ ⊢[PRAAx] zle (ZT.ofNat two * filteredRowCost p T_all Z M2 m c) (ZT.ofNat two * t) :=
    zle_trans hSBD.andE₂ hDom
  have ht := two_mul_zle_cancel ht2
  exact .andI hSBD.andE₁
    (gram_floor_of_row_menu p H B T_all M2 m u c k e t g hp hm hN2 hSBD.andE₁ hH hB hg ht he)

/-! ## Section 2: Filtered Carry & Metric Coordinate-Change Invariance -/

/-- Transport the same row coordinates along equal products with both
column blocks. The filtered rows for the first presentation then factor
through the filtered basis for the second by an integral matrix. -/
private theorem filteredCarryCost_le_of_products {p T Y Z T' Y' Z' M u c : PTm n} (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hY : Γ ⊢[PRAAx] matEq (matMul T Y M (u + c) u) (matMul T' Y' M (u + c) u) M u)
    (hZ : Γ ⊢[PRAAx] matEq (matMul T Z M (u + c) c) (matMul T' Z' M (u + c) c) M c) :
    Γ ⊢[PRAAx] le (filteredCarryCost p T Y Z M u c k) (filteredCarryCost p T' Y' Z' M u c k) := by
  let N := u + c
  let C := filteredRowBasisCoord p T Z M N c
  let D := filteredRowBasis p T Z M N c
  let D' := filteredRowBasis p T' Z' M N c
  have hD := filteredRowBasis_eq_coord_T (Γ := Γ) p T Z M N c
  have image {X X' r : PTm n}
      (h : Γ ⊢[PRAAx] matEq (matMul T X M N r) (matMul T' X' M N r) M r) :
      Γ ⊢[PRAAx] matEq (matMul (matMul C T' N M N) X' N N r) (matMul D X N N r) N r :=
    matEq_trans (matMul_replace_right C N (matEq_symm h))
      (matMul_replace_left X r (matEq_symm hD))
  have aux := integralRect_congr_matEq p _ _ N c hp (wellFormedRect_matMul _ _ _ _ _)
    (image hZ) (filteredRowBasis_clears_aux p T Z M N c hp)
  have fac := filteredRowBasis_universal_factor p T' Z' C N M N c hp hNM
    (filteredRowBasisCoord_integral p T Z M N c hp hNM) aux
  have prod := matEq_trans (matMul_replace_left Y' u (matEq_symm fac.andE₂)) (image hY)
  let s := ratio p k.neg k.pos
  have scaled := matEq_trans (scaleMat_mul_left s _ (matMul D' Y' N N u) N N u)
    (scaleMat_congr_matEq (rationalEq_of_eq (.eqRefl s)) prod)
  exact RationalLocalClearing.clearCost_le_of_integral_factor hp fac.andE₁ (matEq_symm scaled)

/-- The two products determine the filtered carry cost. In particular, the
presentations need not come with a change of basis or a rank hypothesis. -/
theorem filteredCarryCost_eq_of_products {p T Y Z T' Y' Z' M u c : PTm n} (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hY : Γ ⊢[PRAAx] matEq (matMul T Y M (u + c) u) (matMul T' Y' M (u + c) u) M u)
    (hZ : Γ ⊢[PRAAx] matEq (matMul T Z M (u + c) c) (matMul T' Z' M (u + c) c) M c) :
    Γ ⊢[PRAAx] filteredCarryCost p T Y Z M u c k ≐ filteredCarryCost p T' Y' Z' M u c k :=
  le_antisymm (filteredCarryCost_le_of_products k hp hNM hY hZ)
    (filteredCarryCost_le_of_products k hp hNM (matEq_symm hY) (matEq_symm hZ))

/-- Exact invariance of `filteredCarryCost` under invertible right target change `E : (u+c) × (u+c)`:
`T ↦ T · E`, `Y ↦ E⁻¹ · Y`, `Z ↦ E⁻¹ · Z`. -/
theorem filteredCarryCost_mul_right_inv (p T E Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hdetE : Γ ⊢[PRAAx] nonzero (determinant E (u + c))) :
    let N := u + c
    let Einv := ratSmithInv p E N
    let T1 := matMul T E M N N
    let Y1 := matMul Einv Y N N u
    let Z1 := matMul Einv Z N N c
    Γ ⊢[PRAAx] filteredCarryCost p T1 Y1 Z1 M u c k ≐ filteredCarryCost p T Y Z M u c k := by
  intro N Einv T1 Y1 Z1
  have inv := ratSmithInv_mul_right p E N hp hdetE
  have hY := matMul_replace_right T M (matMul_inverse_pair_left Y u inv)
  have hZ := matMul_replace_right T M (matMul_inverse_pair_left Z c inv)
  exact filteredCarryCost_eq_of_products k hp hNM hY hZ

/-- **Full target-coordinate invariance of the Gram stack gain**:
under any invertible `E : (u+c) × (u+c)`, `T₁ = T · E`, `Y₁ = E⁻¹ · Y`, `Z₁ = E⁻¹ · Z`,
`H₁ = Eᵀ H E`, both `hasFullColRank`, `nonzero (det H₁)`, and
`v_p(det H₁) + 2 · filteredStackGain(T₁, Y₁, Z₁) = v_p(det H) + 2 · filteredStackGain(T, Y, Z)`
hold identically in iPRA. -/
theorem filteredStackGain_metric_invariance (p H T Y Z E M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hH : Γ ⊢[PRAAx] nonzero (determinant H (u + c)))
    (hdetE : Γ ⊢[PRAAx] nonzero (determinant E (u + c))) :
    let N := u + c
    let Einv := ratSmithInv p E N
    let T1 := matMul T E M N N
    let Y1 := matMul Einv Y N N u
    let Z1 := matMul Einv Z N N c
    let H1 := matMul (matMul (transpose E N N) H N N N) E N N N
    Γ ⊢[PRAAx] hasFullColRank p T1 M N ⋏ nonzero (determinant H1 N) ⋏
      ZT.eq (value p (determinant H1 N) + ZT.ofNat two * filteredStackGain p T1 Y1 Z1 M u c k)
        (value p (determinant H N) + ZT.ofNat two * filteredStackGain p T Y Z M u c k) := by
  intro N Einv T1 Y1 Z1 H1
  have hCostInv := filteredCost_metric_change_invariance_auto p H T Z E M N c hp hNM hrank hH hdetE
  have hCarryEq := filteredCarryCost_mul_right_inv p T E Y Z M u c k hp hNM hdetE
  refine .andI hCostInv.andE₁ (.andI hCostInv.andE₂.andE₁ (ZT.derive ?_))
  have eCost := ZT.toZ_eq hCostInv.andE₂.andE₂
  have eCarry := natEq hCarryEq
  dsimp only [filteredStackGain] at *
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat] at eCost ⊢
  linear_combination -eCost - Groth.ι (Q.mk Γ two) * eCarry

/-! ## Section 3: Cholesky Diagonalization and Multilevel Lift Bridges -/

/-- **Cholesky diagonal-metric Gram floor**: for symmetric positive-pivot `H` with `p`-integral
`scaledFactor H m`, bounds `g` directly against the diagonal pivot metric
`D := metric pivotWeight m (pairT H m)` and `filteredRowCost / filteredCarryCost` on `(T, B)`. -/
theorem gram_floor_of_cholesky_diag_metric (p H B T M m u c : PTm n) (k e t g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] u + c ≐ m)
    (hNM : Γ ⊢[PRAAx] le m M)
    (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hLInt : Γ ⊢[PRAAx] integralRect p (scaledFactor H m) m m)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M m)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant (metric pivotWeight m (pairT H m)) m)))
    (ht : Γ ⊢[PRAAx] zle (filteredRowCost p T (subMat B zero u m c) M m c) t)
    (he : Γ ⊢[PRAAx] zle
      (ZT.ofNat (filteredCarryCost p T (subMat B zero zero m u) (subMat B zero u m c) M u c k)) e) :
    Γ ⊢[PRAAx] nonzero (determinant H m) ⋏
      zle (g + ZT.ofNat two * (ZT.ofNat u * k - e - t))
        (value p (determinant (gramMatrix H B m) m)) := by
  have hInv := symmetric_cholesky_metricTransform_invariance p T H B M m hp hNM hSym hPos hLInt
    hrank hB
  have hHnz' : Γ ⊢[PRAAx] nonzero (determinant H m) := symmetric_positive_nonzero H m hSym hPos
  have hHDEq := hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hgH : Γ ⊢[PRAAx] zle g (value p (determinant H m)) :=
    zle_congr (ZT.eq_refl _) (ZT.eq_symm hHDEq) hg
  exact .andI hHnz' (gram_floor_of_row_menu p H B T M m u c k e t g hp hm hNM hrank hHnz' hB hgH ht he)

/-- **Cholesky-transformed row-menu Gram floor**: for symmetric positive-pivot `H` with `p`-integral
`L := scaledFactor H m`, bounds the row/carry costs in the diagonalized coordinates
`T' := T · (localSmithInv p L m)`, `B' := L · B` against diagonal metric
`D := metric pivotWeight m (pairT H m)` and transfers back to `gramMatrix H B m`. -/
theorem gram_floor_of_cholesky_transformed_menu (p H B T M m u c : PTm n) (k e t g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] u + c ≐ m)
    (hNM : Γ ⊢[PRAAx] le m M)
    (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hLInt : Γ ⊢[PRAAx] integralRect p (scaledFactor H m) m m)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M m)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant (metric pivotWeight m (pairT H m)) m)))
    (ht : Γ ⊢[PRAAx] zle
      (filteredRowCost p (matMul T (localSmithInv p (scaledFactor H m) m) M m m)
        (subMat (matMul (scaledFactor H m) B m m m) zero u m c) M m c) t)
    (he : Γ ⊢[PRAAx] zle
      (ZT.ofNat (filteredCarryCost p (matMul T (localSmithInv p (scaledFactor H m) m) M m m)
        (subMat (matMul (scaledFactor H m) B m m m) zero zero m u)
        (subMat (matMul (scaledFactor H m) B m m m) zero u m c) M u c k)) e) :
    Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H B m) m) ⋏
      zle (g + ZT.ofNat two * (ZT.ofNat u * k - e - t))
        (value p (determinant (gramMatrix H B m) m)) := by
  let L := scaledFactor H m
  let D := metric pivotWeight m (pairT H m)
  let T' := matMul T (localSmithInv p L m) M m m
  let B' := matMul L B m m m
  have hShift := symmetric_cholesky_det_shift p H m hp hSym hPos
  have hDnz := hShift.andE₂.andE₂.andE₂.andE₁
  have hInv := symmetric_cholesky_metricTransform_invariance p T H B M m hp hNM hSym hPos hLInt
    hrank hB
  have hT'rank := hInv.andE₂.andE₂.andE₁
  have hB'nz := hInv.andE₂.andE₂.andE₂.andE₂.andE₁
  have hHBnz := hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hGramEq := hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hFloor' := gram_floor_of_row_menu p D B' T' M m u c k e t g hp hm hNM hT'rank hDnz hB'nz
    hg ht he
  exact .andI hHBnz (zle_congr (ZT.eq_refl _) hGramEq hFloor')

/-- **Multilevel layer-spanning lift Gram floor**: combines `rowLatticeVal_vcat_drop_ge_layer` with
`gram_floor_of_row_menu` on the stacked menu `T := vcatMat T1 A M1 c_drop m`. When `A` achieves a
near-identity `c_drop × c_drop` tail block in `smithR p T1` coordinates below Smith layer threshold `d`,
the filtered row cost drops by at least `c_drop · d`, immediately strengthening the Gram floor. -/
theorem gram_floor_of_multilevel_lift
    (p H B T1 A P M1 m u c u_drop c_drop b_aux : PTm n) (d k e t_base g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] u + c ≐ m)
    (hm_drop : Γ ⊢[PRAAx] u_drop + c_drop ≐ m)
    (hNM : Γ ⊢[PRAAx] le m M1)
    (hT1Int : Γ ⊢[PRAAx] integralRect p T1 M1 m)
    (hrankT1 : Γ ⊢[PRAAx] hasFullColRank p T1 M1 m)
    (hLayer : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift c_drop) ⟶
      zle ⟨Syn.shift d.pos, Syn.shift d.neg⟩
        (value (Syn.shift p)
          (cell (Syn.shift (RationalLocalSmith.smithS p T1 M1 (u_drop + c_drop)))
            (Syn.shift u_drop + var 0) (Syn.shift u_drop + var 0)))))
    (hP : Γ ⊢[PRAAx] pDivRect p P c_drop c_drop)
    (hNearId : Γ ⊢[PRAAx] matEq
      (subMat (matMul A (RationalLocalSmith.smithR p T1 M1 (u_drop + c_drop))
          c_drop (u_drop + c_drop) (u_drop + c_drop))
        zero u_drop c_drop c_drop)
      (RationalBlockTriangular.matAdd (identityMat c_drop) P c_drop c_drop)
      c_drop c_drop)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H m)))
    (htBase : Γ ⊢[PRAAx] zle (rowLatticeVal p T1 M1 m + ZT.ofNat b_aux) t_base)
    (hAux : Γ ⊢[PRAAx] le
      (auxClearCost p (vcatMat T1 A M1 c_drop m) (subMat B zero u m c) (M1 + c_drop) m c) b_aux)
    (he : Γ ⊢[PRAAx] zle (ZT.ofNat (filteredCarryCost p (vcatMat T1 A M1 c_drop m)
      (subMat B zero zero m u) (subMat B zero u m c) (M1 + c_drop) u c k)) e) :
    let T := vcatMat T1 A M1 c_drop m
    Γ ⊢[PRAAx] hasFullColRank p T (M1 + c_drop) m ⋏
      zle (g + ZT.ofNat two * (ZT.ofNat u * k - e - (t_base - ZT.ofNat c_drop * d)))
        (value p (determinant (gramMatrix H B m) m)) := by
  intro T
  let N_drop := u_drop + c_drop
  let T_drop := vcatMat T1 A M1 c_drop N_drop
  have hNM_drop : Γ ⊢[PRAAx] le N_drop M1 := le_congr hm_drop.eqSymm (.eqRefl M1) hNM
  have hT1Int_drop : Γ ⊢[PRAAx] integralRect p T1 M1 N_drop := by
    ipra_eqSubsts (integralRect (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
      with [.eqRefl p, .eqRefl T1, .eqRefl M1, hm_drop.eqSymm] from hT1Int
      using [RationalMatrixAlgebra.subst_integralRect]
  have hrank_drop : Γ ⊢[PRAAx] hasFullColRank p T1 M1 N_drop :=
    hasFullColRank_congr_dim hm_drop.eqSymm hrankT1
  have hDrop := rowLatticeVal_vcat_drop_ge_layer p T1 A P M1 u_drop c_drop d hp
    hNM_drop hT1Int_drop hrank_drop hLayer hP hNearId
  have hT_eq : Γ ⊢[PRAAx] T_drop ≐ T := by
    ipra_congr (vcatMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl T1, .eqRefl A, .eqRefl M1, .eqRefl c_drop, hm_drop] using [subst_vcatMat]
  have hTrank : Γ ⊢[PRAAx] hasFullColRank p T (M1 + c_drop) m := by
    ipra_eqSubsts (hasFullColRank (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
      with [.eqRefl p, hT_eq, .eqRefl (M1 + c_drop), hm_drop] from hDrop.andE₁
      using [subst_hasFullColRank]
  have hRL1 := rowLatticeVal_congr_args (p := p) (T1 := T1) (T2 := T1) (M1 := M1) (M2 := M1)
    (m1 := N_drop) (m2 := m) (.eqRefl T1) (.eqRefl M1) hm_drop
  have hRL2 := rowLatticeVal_congr_args (p := p) (T1 := T_drop) (T2 := T)
    (M1 := M1 + c_drop) (M2 := M1 + c_drop) (m1 := N_drop) (m2 := m)
    hT_eq (.eqRefl (M1 + c_drop)) hm_drop
  have hAuxZ : Γ ⊢[PRAAx] zle (ZT.ofNat (auxClearCost p T (subMat B zero u m c) (M1 + c_drop) m c))
      (ZT.ofNat b_aux) :=
    le_congr (LeanProofs.IPRA.add_zero _).eqSymm (LeanProofs.IPRA.add_zero _).eqSymm hAux
  have ht : Γ ⊢[PRAAx] zle (filteredRowCost p T (subMat B zero u m c) (M1 + c_drop) m c)
      (t_base - ZT.ofNat c_drop * d) := by
    have hDiff : Γ ⊢[PRAAx] zle (ZT.ofNat c_drop * d)
        (rowLatticeVal p T1 M1 m - rowLatticeVal p T (M1 + c_drop) m) := by
      refine zle_congr (ZT.eq_refl _) ?_ hDrop.andE₂
      refine ZT.derive ?_
      have e1 := ZT.toZ_eq hRL1
      have e2 := ZT.toZ_eq hRL2
      simp only [ZT.toZ_sub]
      linear_combination e1 - e2
    dsimp only [filteredRowCost]
    ipra_zle zsl hDiff + zsl hAuxZ + zsl htBase
  have hNM_stack : Γ ⊢[PRAAx] le m (M1 + c_drop) :=
    le_trans hNM (LeanProofs.IPRA.le_add_right M1 c_drop)
  exact .andI hTrank
    (gram_floor_of_row_menu p H B T (M1 + c_drop) m u c k e (t_base - ZT.ofNat c_drop * d) g
      hp hm hNM_stack hTrank hH hB hg ht he)

/-! ## Section 4: Axiom Verification -/

#print axioms gram_value_eq_hcat_subMat
#print axioms gram_floor_of_filtered_gain
#print axioms gram_floor_of_row_menu
#print axioms gram_floor_of_fixed_gain_stack
#print axioms gram_floor_of_single_block_dominance
#print axioms filteredCarryCost_eq_of_products
#print axioms filteredCarryCost_mul_right_inv
#print axioms filteredStackGain_metric_invariance
#print axioms gram_floor_of_cholesky_diag_metric
#print axioms gram_floor_of_cholesky_transformed_menu
#print axioms gram_floor_of_multilevel_lift

end LeanProofs.IPRA.Analysis.RationalLocalGramBridge
