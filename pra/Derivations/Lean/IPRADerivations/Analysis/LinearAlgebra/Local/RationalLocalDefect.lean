import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLattice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSmith
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeFloor

/-!
# `p`-Local Optimal Carry Stabilization, Exact Lattice Defect, and Quotient Stacks

General `p`-local linear algebra theorems (outside `GRH/`) completing the row/carry
duality and defect analysis of `rh_price.tex` §§3.3.2–3.3.4:

- **Section 1 (`subMat` slicing, `ratSmithL` zero tails, and `vcat(I, A)` lattice duality)**:
  general rectangular submatrix slicing (`integralRect_subMat`, `matEq_subMat`,
  `matEq_vcat_subMat`, `matEq_hcat_subMat`, `matMul_subMat_rows`, `matMul_subMat_cols`),
  block-triangular recognition (`matEq_blockLowerTri_of_subMat_zero`,
  `matEq_blockUpperTri_of_subMat_zero`), `matMul_left_inv_right`, `ratSmithL_mul_bot_zero`,
  shift-permutation swap invariance (`rowLatticeVal_vcat_swap`), and exact
  identity-augmented duality (`rowLatticeVal_vcat_id_top`, `rowLatticeVal_vcat_id_bot`,
  `auxClearCost_eq_neg_rowLatticeVal`, `optCarryCost_eq_neg_rowLatticeVal`).
- **Section 2 (Optimal carry upper bound and stabilization)**:
  `optCarryGain_le_rowLatticeVal`, `optCarryGain_eq_rowLatticeVal_of_scaled_inv_integral`,
  `scaled_rowBasis_inv_integral_of_ge_diag`, `optCarryGain_eq_rowLatticeVal_of_ge_diag`,
  `stabilizeExp`, `optCarryGain_stabilizes_at_exp`, and filtered stack gain
  stabilization (`filteredStackGain_le_stabilized`, `filteredStackGain_eq_stabilized_of_ge_diag`,
  `filteredStackGain_stabilizes_at_exp`).
- **Section 3 (Exact unfiltered and filtered defect identities)**:
  `rawKernelMat`, `filteredKernelMat`, `auxSpanBasis`, `rowLatticeVal_rowBasis_mul_eq`,
  `raw_stack_defect_eq`, `filtered_stack_defect_eq`, `filtered_defect_le_raw_defect`,
  and `filtered_defect_antitone`.
- **Section 4 (Quotient stack matrices `J` and `J_k`)**:
  `quotientStackMat`, `fixedGainStackMat`, `quotientStackMat_val_eq`,
  `fixedGainStackMat_val_eq`, `fixedGainStackMat_eq_quotient_of_ge_diag`, and
  `fixedGainStackMat_stabilized_ceiling`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalLocalDefect

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne embed
  embed_eq_iff embed_congr embed_add embed_zero)
open RationalAlgebra (add_congr add_commutative multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add negative multiply subst_add subst_negative subst_multiply
  multiply_guard)
open RationalDivision (reciprocal reciprocal_nonzero subst_reciprocal multiply_reciprocal_right
  multiply_reciprocal_left multiply_one_left multiply_one_right multiply_zero_left
  multiply_zero_right rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_multiply_congr rationalEq_add_congr rationalEq_negative_congr)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeFactors (factors)
open RationalMatrixAlgebra (cell_congr isEq_self isEq_of_eq isEq_of_ne condVal_one condVal_zero
  identityMat subst_identityMat identityMat_at identityMat_off diagMat subst_diagMat diagMat_diag
  diagMat_off unimodular unimodular_det_unit wellFormed_congr wellFormedRect wellFormedRect_matMul
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq integralRect_matMul
  integralRect_identityMat integralMatrix_of_integralRect subst_integralRect integral_congr
  integral_zero matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left
  matMul_id_right matMul_cell_embedding subst_matMul qsum_split addShiftBody addShiftBody_at
  determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat
  subst_succ_eq_shift)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left
  hcatMat_right integralRect_hcatMat vcatMat subst_vcatMat vcatMat_top vcatMat_bot
  integralRect_vcatMat blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_tr
  blockDiagMat_bl blockDiagMat_br integralRect_blockDiagMat
  shiftPermIdx subst_shiftPermIdx shiftPermIdx_lt shiftPermIdx_ge
  shiftPermMat subst_shiftPermMat shiftPermMat_at shiftPerm_inv matMul_shiftPerm_left)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio subst_ratio
  value_ratio congr_value value_multiply)
open RationalPrimeValuationOrder (value_one value_reciprocal clearExp_integral zle_refl
  zle_trans zle_congr zle_add zle_neg zle_antisymm nonzero_of_rationalEq)
open RationalLocalSmith (isDiagMat isDiagMat_intro isDiagMat_at diagProd_nonzero_iff
  determinant_diag_val nonzero_multiply_iff)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one integralRect_scaleMat
  wellFormedRect_scaleMat diagInvVec subst_diagInvVec diagInvVec_at diagInvMat subst_diagInvMat
  matMul_diag_diagInv_right matMul_diag_diagInv_left clearMatExp subst_clearMatExp clearMatScale
  subst_clearMatScale clearMat subst_clearMat integralRect_clearMat ratSmithL ratSmithLinv
  ratSmithR ratSmithRinv ratSmithS subst_ratSmithL subst_ratSmithLinv subst_ratSmithR
  subst_ratSmithRinv subst_ratSmithS rat_local_smith_unimodular_left
  rat_local_smith_unimodular_right rat_local_smith_factorization rat_local_smith_off_diag_zero
  ratSmithInv subst_ratSmithInv ratSmithInv_mul_right ratSmithInv_mul_left)
open RationalLocalClearing (clearCost subst_clearCost colClearMat rowClearMat subst_rowClearMat
  colClearMat_integral colClearMat_det_val colClearMat_clears colClearMat_optimal
  rowClearMat_integral rowClearMat_det_val rowClearMat_clears)
open RationalLocalLattice (subMat_zero_at integralRect_subMat_zero matEq_subMat_zero matMul_topRows
  matMul_hcat_right matMul_hcat_blockDiag rowEmbedTop rowEmbedTop_integral matMul_rowEmbedTop_vcat
  determinant_scaleMat_ratio_val determinant_blockDiag_scale_id_val
  integralMatrix_product_of_matMul rowBasisCoord subst_rowBasisCoord rowBasisSpan
  subst_rowBasisSpan rowBasis subst_rowBasis rowLatticeVal subst_rowLatticeVal hasFullColRank
  subst_hasFullColRank rowBasisCoord_integral rowBasisSpan_integral rowBasis_eq_topSmith_Rinv
  rowBasis_span_eq rowBasis_det_val rowBasis_universal_factor fullColRank_of_witness
  rowLatticeVal_le_of_integral_comb rowLatticeVal_antitone rowLatticeVal_vcat_le_top
  auxClearCost subst_auxClearCost filteredRowCost subst_filteredRowCost
  filteredRowBasisCoord subst_filteredRowBasisCoord filteredRowBasis subst_filteredRowBasis
  auxClearCost_eq_clearCost_TZ filteredRowBasisCoord_integral filteredRowBasis_eq_coord_T
  filteredRowBasis_clears_aux filteredRowBasis_det_val filteredRowBasis_universal_factor
  filteredRowCost_le_of_filtered_rows filteredRowCost_antitone)
open RationalLocalOptimalCarry (ratSmithInv_det_val rowLatticeVal_congr_matEq
  filteredRowCost_congr_matEq clearCost_congr_matEq rowLatticeVal_mul_right
  optCarryMat subst_optCarryMat optCarryCost subst_optCarryCost
  filteredCarryMat subst_filteredCarryMat filteredCarryCost subst_filteredCarryCost
  filteredStackGain subst_filteredStackGain optCarryMat_integral optCarryMat_det_val
  optCarryMat_clears optCarryCost_optimal filteredCarryCost_le_optCarryCost
  filteredStackGain_monotone)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at integralRect_zeroMat
  matNeg subst_matNeg matNeg_at integralRect_matNeg matAdd subst_matAdd matAdd_at
  matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc
  matEq_hcatMat matEq_vcatMat matMul_zero_left matMul_zero_right matMul_vcat_left
  matMul_hcat_vcat blockLowerTri subst_blockLowerTri blockLowerTri_tl blockLowerTri_tr
  blockLowerTri_bl blockLowerTri_br blockUpperTri subst_blockUpperTri blockUpperTri_tl
  blockUpperTri_tr blockUpperTri_bl blockUpperTri_br matEq_blockLowerTri matEq_blockUpperTri
  determinant_blockLowerTri determinant_blockUpperTri determinant_blockLowerTri_val
  determinant_blockUpperTri_val integralRect_shiftPermMat shiftPerm_inv_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local arithmetic, formula, and valuation helpers -/

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  LeanProofs.IPRA.zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  LeanProofs.IPRA.add_zero a

private theorem ipra_add_comm (a b : PTm n) : Γ ⊢[PRAAx] a + b ≐ b + a :=
  LeanProofs.IPRA.add_comm a b

private theorem ipra_add_assoc (a b c : PTm n) : Γ ⊢[PRAAx] (a + b) + c ≐ a + (b + c) :=
  LeanProofs.IPRA.add_assoc a b c

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  LeanProofs.IPRA.le_add_right a b

private theorem ipra_le_add_left (a b : PTm n) : Γ ⊢[PRAAx] le a (b + a) :=
  LeanProofs.IPRA.le_add_left a b

private theorem ipra_add_le_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a + b) (a + c) := by
  have sp : Γ ⊢[PRAAx] c ≐ b + monus c b := eq_add_of_le (Γ := Γ) h
  have eqSum : Γ ⊢[PRAAx] a + c ≐ (a + b) + monus c b := by
    apply deriveNat
    have hs := natEq sp
    simp only [Q.mk_add, map_add] at hs ⊢
    linear_combination hs
  exact le_congr (.eqRefl (a + b)) eqSum.eqSymm (ipra_le_add_right (a + b) (monus c b))

private theorem ipra_add_lt_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt (a + b) (a + c) := by
  have sp : Γ ⊢[PRAAx] c ≐ succ b + monus c (succ b) := eq_add_of_le (Γ := Γ) h
  have eqSum : Γ ⊢[PRAAx] succ (a + b) + monus c (succ b) ≐ a + c := by
    apply deriveNat
    have hs := natEq sp
    simp only [Q.mk_add, Q.mk_succ, map_add, map_one] at hs ⊢
    linear_combination -hs
  exact le_congr (.eqRefl (succ (a + b))) eqSum (ipra_le_add_right (succ (a + b)) (monus c (succ b)))

private theorem ipra_add_monus_lt {p q i : PTm n}
    (hle : Γ ⊢[PRAAx] le p i) (hlt : Γ ⊢[PRAAx] lt i (p + q)) :
    Γ ⊢[PRAAx] lt (PTm.monus i p) q := by
  refine .orE (lt_or_le (PTm.monus i p) q) Prf.hyp0 ?_
  have h1 : (le q (PTm.monus i p) :: Γ) ⊢[PRAAx] le (p + q) (p + PTm.monus i p) :=
    ipra_add_le_add_left Prf.hyp0
  have h2 : (le q (PTm.monus i p) :: Γ) ⊢[PRAAx] le (p + q) i :=
    le_congr (.eqRefl _) (eq_add_of_le hle.wk).eqSymm h1
  exact lt_irrefl i _ (lt_of_lt_of_le hlt.wk h2)

private theorem ipra_monus_congr {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] PTm.monus a b ≐ PTm.monus a' b' := by
  ipra_congr (PTm.monus (var 0) (var 1) : PTm 2) with [ha, hb]

private theorem ipra_monus_add_left (p k : PTm n) :
    Γ ⊢[PRAAx] PTm.monus (p + k) p ≐ k :=
  LeanProofs.IPRA.add_monus' k p

private theorem subMat_congr {A A' r0 r0' c0 c0' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r0 ≐ r0') (hc : Γ ⊢[PRAAx] c0 ≐ c0')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0' c0' M' N' := by
  ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hA, hr, hc, hM, hN] using [subst_subMat]

private theorem subst_zle {l : ℕ} (σ : Fin n → PTm l) (u v : ZT n) :
    (zle u v).subst σ = zle (u.subst σ) (v.subst σ) := by
  simp only [zle, subst_le, PTm.subst_add, ZT.subst]

private theorem subst_zt_mk {l : ℕ} (σ : Fin n → PTm l) (a b : PTm n) :
    (⟨a, b⟩ : ZT n).subst σ = ⟨Syn.subst σ a, Syn.subst σ b⟩ := rfl

private theorem matEq_subMat_zero_id (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat A zero zero M N) A M N := by
  refine matEq_intro _ A M N ?_
  simpa only [Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using
    rationalEq_of_eq (subMat_zero_at (Syn.shift (Syn.shift A))
      (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift N)) (var 1) (var 0) Prf.hyp1 Prf.hyp0)

private theorem identityMat_diag' (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (identityMat m) i i ≐ scalarOne :=
  (identityMat_at m i i hi hi).eqTrans (condVal_one (isEq_self i))

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  ZT.derive rfl

private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) :
    Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem det_val_of_matEq {p A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq A B m m) (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (value p (determinant B m)) :=
  congr_value p (determinant A m) (determinant B m) hp hB (determinant_congr_matEq A B m heq)

private theorem det_val_mul_right {p A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m)) (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul A B m m m) m) ⋏
      ZT.eq (value p (determinant (matMul A B m m m) m)) (value p (determinant A m) + value p (determinant B m)) := by
  have hvm := value_multiply p (determinant A m) (determinant B m) hp hA hB
  have hc := congr_value p (determinant (matMul A B m m m) m)
    (multiply (determinant A m) (determinant B m)) hp hvm.andE₁ (determinant_matMul A B m)
  refine .andI hc.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hc.andE₂
  have e2 := ZT.toZ_eq hvm.andE₂
  rw [e1, e2]

private theorem det_val_split_mul {p A B C m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq A (matMul B C m m m) m m)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] (nonzero (determinant B m) ⋏ nonzero (determinant C m)) ⋏
      ZT.eq (value p (determinant A m)) (value p (determinant B m) + value p (determinant C m)) := by
  have hdetEq := rationalEq_trans (determinant_congr_matEq A (matMul B C m m m) m heq)
    (determinant_matMul (Γ := Γ) B C m)
  have hnzProd : Γ ⊢[PRAAx] nonzero (multiply (determinant B m) (determinant C m)) :=
    nonzero_of_rationalEq hA (rationalEq_symm hdetEq)
  have hnzBC : Γ ⊢[PRAAx] nonzero (determinant B m) ⋏ nonzero (determinant C m) :=
    (nonzero_multiply_iff (determinant B m) (determinant C m)).iffMp hnzProd
  have hvm := value_multiply p (determinant B m) (determinant C m) hp hnzBC.andE₁ hnzBC.andE₂
  have hc := congr_value p (determinant A m) (multiply (determinant B m) (determinant C m))
    hp hvm.andE₁ hdetEq
  refine .andI hnzBC (ZT.derive ?_)
  have e1 := ZT.toZ_eq hc.andE₂
  have e2 := ZT.toZ_eq hvm.andE₂
  rw [e1, e2]

private theorem all_shift_var0 {P : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] .all P) :
    Γ.map Fm.shift ⊢[PRAAx] P := by
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      .all (P.subst (Syn.up (fun i : Fin n => (var i.succ : PTm (n + 1))))) := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_all] using h.shift
  have ha : Γ.map Fm.shift ⊢[PRAAx] P.subst (fun i => Syn.subst (Syn.inst (var 0))
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) := by
    simpa only [Syn.inst_zero, Fm.subst_subst] using hs.allE (var 0)
  have hid : (fun i : Fin (n + 1) => Syn.subst (Syn.inst (var 0))
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) =
      (var : Fin (n + 1) → PTm (n + 1)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Syn.up, Syn.subst_var, Syn.inst]
    | succ j => simp [Syn.up, Syn.shift, Syn.subst_var, Syn.inst]
  rw [hid, Fm.subst_id] at ha
  exact ha

/-! ## Section 1: General `subMat` Slicing, `ratSmithL` Zero-Tail, and `vcat(I, A)` Lattice Duality -/

theorem integralRect_subMat (p A r0 c0 M N M' N' : PTm n)
    (hM : Γ ⊢[PRAAx] le (r0 + M) M') (hN : Γ ⊢[PRAAx] le (c0 + N) N')
    (hA : Γ ⊢[PRAAx] integralRect p A M' N') :
    Γ ⊢[PRAAx] integralRect p (subMat A r0 c0 M N) M N := by
  refine integralRect_intro p (subMat A r0 c0 M N) M N ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let r0₂ := Syn.shift (Syn.shift r0)
  let c0₂ := Syn.shift (Syn.shift c0)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let M'₂ := Syn.shift (Syn.shift M')
  let N'₂ := Syn.shift (Syn.shift N')
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] le (r0₂ + M₂) M'₂ := by
    simpa only [Δ, r0₂, M₂, M'₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_le, PTm.subst_add, Syn.shift] using hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] le (c0₂ + N₂) N'₂ := by
    simpa only [Δ, c0₂, N₂, N'₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_le, PTm.subst_add, Syn.shift] using hN.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ M'₂ N'₂ := by
    simpa only [Δ, p₂, A₂, M'₂, N'₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hi' : Δ ⊢[PRAAx] lt (r0₂ + var 1) M'₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hM₂
  have hj' : Δ ⊢[PRAAx] lt (c0₂ + var 0) N'₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp0) hN₂
  have hc : Δ ⊢[PRAAx] cell (subMat A₂ r0₂ c0₂ M₂ N₂) (var 1) (var 0) ≐
      cell A₂ (r0₂ + var 1) (c0₂ + var 0) :=
    subMat_at A₂ r0₂ c0₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hi : Δ ⊢[PRAAx] integral p₂ (cell (subMat A₂ r0₂ c0₂ M₂ N₂) (var 1) (var 0)) :=
    integral_congr (.eqRefl p₂) hc.eqSymm (integralRect_at hA₂ hi' hj')
  simpa only [Δ, p₂, A₂, r0₂, c0₂, M₂, N₂, Syn.shift, subst_subMat] using hi

theorem matEq_subMat {A B r0 c0 M N M' N' : PTm n}
    (hM : Γ ⊢[PRAAx] le (r0 + M) M') (hN : Γ ⊢[PRAAx] le (c0 + N) N')
    (hAB : Γ ⊢[PRAAx] matEq A B M' N') :
    Γ ⊢[PRAAx] matEq (subMat A r0 c0 M N) (subMat B r0 c0 M N) M N := by
  refine matEq_intro (subMat A r0 c0 M N) (subMat B r0 c0 M N) M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let r0₂ := Syn.shift (Syn.shift r0)
  let c0₂ := Syn.shift (Syn.shift c0)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let M'₂ := Syn.shift (Syn.shift M')
  let N'₂ := Syn.shift (Syn.shift N')
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] le (r0₂ + M₂) M'₂ := by
    simpa only [Δ, r0₂, M₂, M'₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_le, PTm.subst_add, Syn.shift] using hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] le (c0₂ + N₂) N'₂ := by
    simpa only [Δ, c0₂, N₂, N'₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_le, PTm.subst_add, Syn.shift] using hN.shift.shift.wk.wk
  have hAB₂ : Δ ⊢[PRAAx] matEq A₂ B₂ M'₂ N'₂ := by
    simpa only [Δ, A₂, B₂, M'₂, N'₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, Syn.shift] using hAB.shift.shift.wk.wk
  have hi' : Δ ⊢[PRAAx] lt (r0₂ + var 1) M'₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hM₂
  have hj' : Δ ⊢[PRAAx] lt (c0₂ + var 0) N'₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp0) hN₂
  have hL : Δ ⊢[PRAAx] cell (subMat A₂ r0₂ c0₂ M₂ N₂) (var 1) (var 0) ≐
      cell A₂ (r0₂ + var 1) (c0₂ + var 0) :=
    subMat_at A₂ r0₂ c0₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hR : Δ ⊢[PRAAx] cell (subMat B₂ r0₂ c0₂ M₂ N₂) (var 1) (var 0) ≐
      cell B₂ (r0₂ + var 1) (c0₂ + var 0) :=
    subMat_at B₂ r0₂ c0₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have req : Δ ⊢[PRAAx] rationalEq
      (cell (subMat A₂ r0₂ c0₂ M₂ N₂) (var 1) (var 0))
      (cell (subMat B₂ r0₂ c0₂ M₂ N₂) (var 1) (var 0)) :=
    rationalEq_trans (rationalEq_of_eq hL)
      (rationalEq_trans (matEq_at hAB₂ hi' hj') (rationalEq_of_eq hR.eqSymm))
  simpa only [Δ, A₂, B₂, r0₂, c0₂, M₂, N₂, Syn.shift, subst_subMat] using req

theorem matEq_subMat_vcat_top (A B M1 M2 N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (vcatMat A B M1 M2 N) zero zero M1 N) A M1 N := by
  refine matEq_intro _ A M1 N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M1₂ := Syn.shift (Syn.shift M1)
  let M2₂ := Syn.shift (Syn.shift M2)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M1₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSub : Δ ⊢[PRAAx] cell (subMat (vcatMat A₂ B₂ M1₂ M2₂ N₂) zero zero M1₂ N₂) (var 1) (var 0) ≐
      cell (vcatMat A₂ B₂ M1₂ M2₂ N₂) (var 1) (var 0) :=
    subMat_zero_at (vcatMat A₂ B₂ M1₂ M2₂ N₂) M1₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hTop : Δ ⊢[PRAAx] cell (vcatMat A₂ B₂ M1₂ M2₂ N₂) (var 1) (var 0) ≐
      cell A₂ (var 1) (var 0) :=
    vcatMat_top A₂ B₂ M1₂ M2₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, B₂, M1₂, M2₂, N₂, Syn.shift, subst_subMat, subst_vcatMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq (hSub.eqTrans hTop)

theorem matEq_subMat_vcat_bot (A B M1 M2 N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (vcatMat A B M1 M2 N) M1 zero M2 N) B M2 N := by
  refine matEq_intro _ B M2 N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M1₂ := Syn.shift (Syn.shift M1)
  let M2₂ := Syn.shift (Syn.shift M2)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M2₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSub : Δ ⊢[PRAAx] cell (subMat (vcatMat A₂ B₂ M1₂ M2₂ N₂) M1₂ zero M2₂ N₂) (var 1) (var 0) ≐
      cell (vcatMat A₂ B₂ M1₂ M2₂ N₂) (M1₂ + var 1) (zero + var 0) :=
    subMat_at (vcatMat A₂ B₂ M1₂ M2₂ N₂) M1₂ zero M2₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hCell : Δ ⊢[PRAAx] cell (vcatMat A₂ B₂ M1₂ M2₂ N₂) (M1₂ + var 1) (zero + var 0) ≐
      cell (vcatMat A₂ B₂ M1₂ M2₂ N₂) (M1₂ + var 1) (var 0) :=
    cell_congr (.eqRefl _) (.eqRefl _) (ipra_zero_add (var 0))
  have hBot : Δ ⊢[PRAAx] cell (vcatMat A₂ B₂ M1₂ M2₂ N₂) (M1₂ + var 1) (var 0) ≐
      cell B₂ (PTm.monus (M1₂ + var 1) M1₂) (var 0) :=
    vcatMat_bot A₂ B₂ M1₂ M2₂ N₂ (M1₂ + var 1) (var 0)
      (ipra_le_add_right M1₂ (var 1)) (ipra_add_lt_add_left Prf.hyp1) Prf.hyp0
  have hFin : Δ ⊢[PRAAx] cell B₂ (PTm.monus (M1₂ + var 1) M1₂) (var 0) ≐
      cell B₂ (var 1) (var 0) :=
    cell_congr (.eqRefl B₂) (ipra_monus_add_left M1₂ (var 1)) (.eqRefl (var 0))
  simpa only [Δ, A₂, B₂, M1₂, M2₂, N₂, Syn.shift, subst_subMat, subst_vcatMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq
      (hSub.eqTrans (hCell.eqTrans (hBot.eqTrans hFin)))

theorem matEq_subMat_hcat_left (A B M N1 N2 : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M N1 N2) zero zero M N1) A M N1 := by
  refine matEq_intro _ A M N1 ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N1₂ := Syn.shift (Syn.shift N1)
  let N2₂ := Syn.shift (Syn.shift N2)
  let Δ := lt (var 0) N1₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSub : Δ ⊢[PRAAx] cell (subMat (hcatMat A₂ B₂ M₂ N1₂ N2₂) zero zero M₂ N1₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ B₂ M₂ N1₂ N2₂) (var 1) (var 0) :=
    subMat_zero_at (hcatMat A₂ B₂ M₂ N1₂ N2₂) M₂ N1₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hLeft : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ N1₂ N2₂) (var 1) (var 0) ≐
      cell A₂ (var 1) (var 0) :=
    hcatMat_left A₂ B₂ M₂ N1₂ N2₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, B₂, M₂, N1₂, N2₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq (hSub.eqTrans hLeft)

theorem matEq_subMat_hcat_right (A B M N1 N2 : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M N1 N2) zero N1 M N2) B M N2 := by
  refine matEq_intro _ B M N2 ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N1₂ := Syn.shift (Syn.shift N1)
  let N2₂ := Syn.shift (Syn.shift N2)
  let Δ := lt (var 0) N2₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSub : Δ ⊢[PRAAx] cell (subMat (hcatMat A₂ B₂ M₂ N1₂ N2₂) zero N1₂ M₂ N2₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ B₂ M₂ N1₂ N2₂) (zero + var 1) (N1₂ + var 0) :=
    subMat_at (hcatMat A₂ B₂ M₂ N1₂ N2₂) zero N1₂ M₂ N2₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hCell : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ N1₂ N2₂) (zero + var 1) (N1₂ + var 0) ≐
      cell (hcatMat A₂ B₂ M₂ N1₂ N2₂) (var 1) (N1₂ + var 0) :=
    cell_congr (.eqRefl _) (ipra_zero_add (var 1)) (.eqRefl _)
  have hRight : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ N1₂ N2₂) (var 1) (N1₂ + var 0) ≐
      cell B₂ (var 1) (PTm.monus (N1₂ + var 0) N1₂) :=
    hcatMat_right A₂ B₂ M₂ N1₂ N2₂ (var 1) (N1₂ + var 0)
      Prf.hyp1 (ipra_le_add_right N1₂ (var 0)) (ipra_add_lt_add_left Prf.hyp0)
  have hFin : Δ ⊢[PRAAx] cell B₂ (var 1) (PTm.monus (N1₂ + var 0) N1₂) ≐
      cell B₂ (var 1) (var 0) :=
    cell_congr (.eqRefl B₂) (.eqRefl (var 1)) (ipra_monus_add_left N1₂ (var 0))
  simpa only [Δ, A₂, B₂, M₂, N1₂, N2₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq
      (hSub.eqTrans (hCell.eqTrans (hRight.eqTrans hFin)))

theorem matEq_vcat_subMat (A M1 M2 N : PTm n) :
    Γ ⊢[PRAAx] matEq A
      (vcatMat (subMat A zero zero M1 N) (subMat A M1 zero M2 N) M1 M2 N) (M1 + M2) N := by
  refine matEq_intro A _ (M1 + M2) N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M1₂ := Syn.shift (Syn.shift M1)
  let M2₂ := Syn.shift (Syn.shift M2)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) (M1₂ + M2₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have eq : Δ ⊢[PRAAx] cell A₂ (var 1) (var 0) ≐
      cell (vcatMat (subMat A₂ zero zero M1₂ N₂) (subMat A₂ M1₂ zero M2₂ N₂) M1₂ M2₂ N₂)
        (var 1) (var 0) := by
    refine .orE (lt_or_le (var 1) M1₂) ?_ ?_
    · let Δt := lt (var 1) M1₂ :: Δ
      have hV : Δt ⊢[PRAAx]
          cell (vcatMat (subMat A₂ zero zero M1₂ N₂) (subMat A₂ M1₂ zero M2₂ N₂) M1₂ M2₂ N₂) (var 1) (var 0) ≐
          cell (subMat A₂ zero zero M1₂ N₂) (var 1) (var 0) :=
        vcatMat_top (subMat A₂ zero zero M1₂ N₂) (subMat A₂ M1₂ zero M2₂ N₂) M1₂ M2₂ N₂
          (var 1) (var 0) Prf.hyp0 Prf.hyp0.wk
      have hS : Δt ⊢[PRAAx] cell (subMat A₂ zero zero M1₂ N₂) (var 1) (var 0) ≐
          cell A₂ (var 1) (var 0) :=
        subMat_zero_at A₂ M1₂ N₂ (var 1) (var 0) Prf.hyp0 Prf.hyp0.wk
      exact (hV.eqTrans hS).eqSymm
    · let Δb := le M1₂ (var 1) :: Δ
      have hiM2 : Δb ⊢[PRAAx] lt (PTm.monus (var 1) M1₂) M2₂ :=
        ipra_add_monus_lt Prf.hyp0 Prf.hyp1.wk
      have hV : Δb ⊢[PRAAx]
          cell (vcatMat (subMat A₂ zero zero M1₂ N₂) (subMat A₂ M1₂ zero M2₂ N₂) M1₂ M2₂ N₂) (var 1) (var 0) ≐
          cell (subMat A₂ M1₂ zero M2₂ N₂) (PTm.monus (var 1) M1₂) (var 0) :=
        vcatMat_bot (subMat A₂ zero zero M1₂ N₂) (subMat A₂ M1₂ zero M2₂ N₂) M1₂ M2₂ N₂
          (var 1) (var 0) Prf.hyp0 Prf.hyp1.wk Prf.hyp0.wk
      have hS : Δb ⊢[PRAAx] cell (subMat A₂ M1₂ zero M2₂ N₂) (PTm.monus (var 1) M1₂) (var 0) ≐
          cell A₂ (M1₂ + PTm.monus (var 1) M1₂) (zero + var 0) :=
        subMat_at A₂ M1₂ zero M2₂ N₂ (PTm.monus (var 1) M1₂) (var 0) hiM2 Prf.hyp0.wk
      have hC : Δb ⊢[PRAAx] cell A₂ (M1₂ + PTm.monus (var 1) M1₂) (zero + var 0) ≐
          cell A₂ (var 1) (var 0) :=
        cell_congr (.eqRefl A₂) (eq_add_of_le (Γ := Δb) Prf.hyp0).eqSymm (ipra_zero_add (var 0))
      exact (hV.eqTrans (hS.eqTrans hC)).eqSymm
  simpa only [Δ, A₂, M1₂, M2₂, N₂, Syn.shift, subst_vcatMat, subst_subMat,
    ConciseIPRA.PTm.subst_zero, PTm.subst_add] using rationalEq_of_eq eq

theorem matEq_hcat_subMat (A M N1 N2 : PTm n) :
    Γ ⊢[PRAAx] matEq A
      (hcatMat (subMat A zero zero M N1) (subMat A zero N1 M N2) M N1 N2) M (N1 + N2) := by
  refine matEq_intro A _ M (N1 + N2) ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N1₂ := Syn.shift (Syn.shift N1)
  let N2₂ := Syn.shift (Syn.shift N2)
  let Δ := lt (var 0) (N1₂ + N2₂) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have eq : Δ ⊢[PRAAx] cell A₂ (var 1) (var 0) ≐
      cell (hcatMat (subMat A₂ zero zero M₂ N1₂) (subMat A₂ zero N1₂ M₂ N2₂) M₂ N1₂ N2₂)
        (var 1) (var 0) := by
    refine .orE (lt_or_le (var 0) N1₂) ?_ ?_
    · let Δl := lt (var 0) N1₂ :: Δ
      have hH : Δl ⊢[PRAAx]
          cell (hcatMat (subMat A₂ zero zero M₂ N1₂) (subMat A₂ zero N1₂ M₂ N2₂) M₂ N1₂ N2₂) (var 1) (var 0) ≐
          cell (subMat A₂ zero zero M₂ N1₂) (var 1) (var 0) :=
        hcatMat_left (subMat A₂ zero zero M₂ N1₂) (subMat A₂ zero N1₂ M₂ N2₂) M₂ N1₂ N2₂
          (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      have hS : Δl ⊢[PRAAx] cell (subMat A₂ zero zero M₂ N1₂) (var 1) (var 0) ≐
          cell A₂ (var 1) (var 0) :=
        subMat_zero_at A₂ M₂ N1₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      exact (hH.eqTrans hS).eqSymm
    · let Δr := le N1₂ (var 0) :: Δ
      have hjN2 : Δr ⊢[PRAAx] lt (PTm.monus (var 0) N1₂) N2₂ :=
        ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk
      have hH : Δr ⊢[PRAAx]
          cell (hcatMat (subMat A₂ zero zero M₂ N1₂) (subMat A₂ zero N1₂ M₂ N2₂) M₂ N1₂ N2₂) (var 1) (var 0) ≐
          cell (subMat A₂ zero N1₂ M₂ N2₂) (var 1) (PTm.monus (var 0) N1₂) :=
        hcatMat_right (subMat A₂ zero zero M₂ N1₂) (subMat A₂ zero N1₂ M₂ N2₂) M₂ N1₂ N2₂
          (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
      have hS : Δr ⊢[PRAAx] cell (subMat A₂ zero N1₂ M₂ N2₂) (var 1) (PTm.monus (var 0) N1₂) ≐
          cell A₂ (zero + var 1) (N1₂ + PTm.monus (var 0) N1₂) :=
        subMat_at A₂ zero N1₂ M₂ N2₂ (var 1) (PTm.monus (var 0) N1₂) Prf.hyp1.wk hjN2
      have hC : Δr ⊢[PRAAx] cell A₂ (zero + var 1) (N1₂ + PTm.monus (var 0) N1₂) ≐
          cell A₂ (var 1) (var 0) :=
        cell_congr (.eqRefl A₂) (ipra_zero_add (var 1)) (eq_add_of_le (Γ := Δr) Prf.hyp0).eqSymm
      exact (hH.eqTrans (hS.eqTrans hC)).eqSymm
  simpa only [Δ, A₂, M₂, N1₂, N2₂, Syn.shift, subst_hcatMat, subst_subMat,
    ConciseIPRA.PTm.subst_zero, PTm.subst_add] using rationalEq_of_eq eq

theorem matMul_subMat_rows (A B r0 m M K N : PTm n) (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (matMul (subMat A r0 zero m K) B m K N)
      (subMat (matMul A B M K N) r0 zero m N) m N := by
  refine matEq_intro _ _ m N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let r0₂ := Syn.shift (Syn.shift r0)
  let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M)
  let K₂ := Syn.shift (Syn.shift K)
  let N₂ := Syn.shift (Syn.shift N)
  let S₂ := subMat A₂ r0₂ zero m₂ K₂
  let Δ := lt (var 0) N₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r0₂ + m₂) M₂ := by
    simpa only [Δ, r0₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_le, PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hRowM : Δ ⊢[PRAAx] lt (r0₂ + var 1) M₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂
  have hL : Δ ⊢[PRAAx] embed (cell (matMul S₂ B₂ m₂ K₂ N₂) (var 1) (var 0)) ≐
      GaussianRationalMatrixFiniteSums.scalarDot
        (matrix S₂ m₂ K₂) (matrix B₂ K₂ N₂) K₂ (var 1) (var 0) :=
    matMul_cell_embedding S₂ B₂ m₂ K₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hSum : Δ ⊢[PRAAx]
      GaussianRationalMatrixFiniteSums.scalarDot (matrix S₂ m₂ K₂) (matrix B₂ K₂ N₂) K₂ (var 1) (var 0) ≐
      GaussianRationalMatrixFiniteSums.scalarDot (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) K₂ (r0₂ + var 1) (var 0) := by
    unfold GaussianRationalMatrixFiniteSums.scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ K₂ _ _ ?_
    refine .allI (.impI ?_)
    let A₃ := Syn.shift A₂; let B₃ := Syn.shift B₂; let r0₃ := Syn.shift r0₂
    let m₃ := Syn.shift m₂; let M₃ := Syn.shift M₂; let K₃ := Syn.shift K₂; let N₃ := Syn.shift N₂
    let S₃ := subMat A₃ r0₃ zero m₃ K₃
    let k : PTm (n + 3) := var 0
    let i' : PTm (n + 3) := var 2
    let j' : PTm (n + 3) := var 1
    let Δ' := lt k K₃ :: Δ.map Fm.shift
    have hi' : Δ' ⊢[PRAAx] lt i' m₃ := by
      simpa only [Δ', Δ, List.map_cons, i', m₃, m₂, Fm.shift, subst_lt, Syn.shift,
        Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 1) m₂).shift.wk
    have hRowM' : Δ' ⊢[PRAAx] lt (r0₃ + i') M₃ := by
      simpa only [Δ', Δ, List.map_cons, i', r0₃, M₃, Fm.shift, subst_lt, PTm.subst_add,
        Syn.shift, Syn.subst_var, Fin.succ_one_eq_two] using hRowM.shift.wk
    have hAcell : Δ' ⊢[PRAAx] cell (matrix S₃ m₃ K₃) i' k ≐ cell (matrix A₃ M₃ K₃) (r0₃ + i') k :=
      (matrix_lookup S₃ m₃ K₃ i' k hi' Prf.hyp0).eqTrans
        ((embed_congr ((subMat_at A₃ r0₃ zero m₃ K₃ i' k hi' Prf.hyp0).eqTrans
          (cell_congr (.eqRefl A₃) (.eqRefl _) (ipra_zero_add k)))).eqTrans
          (matrix_lookup A₃ M₃ K₃ (r0₃ + i') k hRowM' Prf.hyp0).eqSymm)
    have hLb := scalar_body_at (Γ := Δ') (matrix S₃ m₃ K₃) (matrix B₃ K₃ N₃) i' j' k
    have hRb := scalar_body_at (Γ := Δ') (matrix A₃ M₃ K₃) (matrix B₃ K₃ N₃) (r0₃ + i') j' k
    simpa only [Δ', S₃, S₂, A₃, B₃, r0₃, m₃, M₃, K₃, N₃, k, i', j', Syn.shift,
      Syn.subst_var, Fin.succ_one_eq_two, Fin.succ_zero_eq_one,
      subst_scalarData, subst_matrix, subst_subMat, ConciseIPRA.PTm.subst_zero, PTm.subst_add] using
      hLb.eqTrans ((qmul_congr hAcell (.eqRefl _)).eqTrans hRb.eqSymm)
  have hRsub : Δ ⊢[PRAAx] embed (cell (subMat (matMul A₂ B₂ M₂ K₂ N₂) r0₂ zero m₂ N₂) (var 1) (var 0)) ≐
      embed (cell (matMul A₂ B₂ M₂ K₂ N₂) (r0₂ + var 1) (var 0)) :=
    embed_congr ((subMat_at (matMul A₂ B₂ M₂ K₂ N₂) r0₂ zero m₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) (.eqRefl _) (ipra_zero_add (var 0))))
  have hR : Δ ⊢[PRAAx] embed (cell (subMat (matMul A₂ B₂ M₂ K₂ N₂) r0₂ zero m₂ N₂) (var 1) (var 0)) ≐
      GaussianRationalMatrixFiniteSums.scalarDot (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) K₂ (r0₂ + var 1) (var 0) :=
    hRsub.eqTrans (matMul_cell_embedding A₂ B₂ M₂ K₂ N₂ (r0₂ + var 1) (var 0) hRowM Prf.hyp0)
  have req := (embed_eq_iff (Γ := Δ) _ _).iffMp ((hL.eqTrans hSum).eqTrans hR.eqSymm)
  simpa only [Δ, S₂, A₂, B₂, r0₂, m₂, M₂, K₂, N₂, Syn.shift, subst_matMul, subst_subMat,
    ConciseIPRA.PTm.subst_zero] using req

theorem matMul_subMat_cols (A B M K c0 kN N : PTm n) (hn : Γ ⊢[PRAAx] le (c0 + kN) N) :
    Γ ⊢[PRAAx] matEq (matMul A (subMat B zero c0 K kN) M K kN)
      (subMat (matMul A B M K N) zero c0 M kN) M kN := by
  refine matEq_intro _ _ M kN ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let K₂ := Syn.shift (Syn.shift K)
  let c0₂ := Syn.shift (Syn.shift c0)
  let kN₂ := Syn.shift (Syn.shift kN)
  let N₂ := Syn.shift (Syn.shift N)
  let S₂ := subMat B₂ zero c0₂ K₂ kN₂
  let Δ := lt (var 0) kN₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hn₂ : Δ ⊢[PRAAx] le (c0₂ + kN₂) N₂ := by
    simpa only [Δ, c0₂, kN₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_le, PTm.subst_add, Syn.shift] using hn.shift.shift.wk.wk
  have hColN : Δ ⊢[PRAAx] lt (c0₂ + var 0) N₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp0) hn₂
  have hL : Δ ⊢[PRAAx] embed (cell (matMul A₂ S₂ M₂ K₂ kN₂) (var 1) (var 0)) ≐
      GaussianRationalMatrixFiniteSums.scalarDot
        (matrix A₂ M₂ K₂) (matrix S₂ K₂ kN₂) K₂ (var 1) (var 0) :=
    matMul_cell_embedding A₂ S₂ M₂ K₂ kN₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hSum : Δ ⊢[PRAAx]
      GaussianRationalMatrixFiniteSums.scalarDot (matrix A₂ M₂ K₂) (matrix S₂ K₂ kN₂) K₂ (var 1) (var 0) ≐
      GaussianRationalMatrixFiniteSums.scalarDot (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) K₂ (var 1) (c0₂ + var 0) := by
    unfold GaussianRationalMatrixFiniteSums.scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ K₂ _ _ ?_
    refine .allI (.impI ?_)
    let A₃ := Syn.shift A₂; let B₃ := Syn.shift B₂; let M₃ := Syn.shift M₂
    let K₃ := Syn.shift K₂; let c0₃ := Syn.shift c0₂; let kN₃ := Syn.shift kN₂; let N₃ := Syn.shift N₂
    let S₃ := subMat B₃ zero c0₃ K₃ kN₃
    let k : PTm (n + 3) := var 0
    let i' : PTm (n + 3) := var 2
    let j' : PTm (n + 3) := var 1
    let Δ' := lt k K₃ :: Δ.map Fm.shift
    have hj' : Δ' ⊢[PRAAx] lt j' kN₃ := by
      simpa only [Δ', Δ, List.map_cons, j', kN₃, kN₂, Fm.shift, subst_lt, Syn.shift,
        Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) kN₂).shift.wk
    have hColN' : Δ' ⊢[PRAAx] lt (c0₃ + j') N₃ := by
      simpa only [Δ', Δ, List.map_cons, j', c0₃, N₃, Fm.shift, subst_lt, PTm.subst_add,
        Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using hColN.shift.wk
    have hBcell : Δ' ⊢[PRAAx] cell (matrix S₃ K₃ kN₃) k j' ≐ cell (matrix B₃ K₃ N₃) k (c0₃ + j') :=
      (matrix_lookup S₃ K₃ kN₃ k j' Prf.hyp0 hj').eqTrans
        ((embed_congr ((subMat_at B₃ zero c0₃ K₃ kN₃ k j' Prf.hyp0 hj').eqTrans
          (cell_congr (.eqRefl B₃) (ipra_zero_add k) (.eqRefl _)))).eqTrans
          (matrix_lookup B₃ K₃ N₃ k (c0₃ + j') Prf.hyp0 hColN').eqSymm)
    have hLb := scalar_body_at (Γ := Δ') (matrix A₃ M₃ K₃) (matrix S₃ K₃ kN₃) i' j' k
    have hRb := scalar_body_at (Γ := Δ') (matrix A₃ M₃ K₃) (matrix B₃ K₃ N₃) i' (c0₃ + j') k
    simpa only [Δ', S₃, S₂, A₃, B₃, M₃, K₃, c0₃, kN₃, N₃, k, i', j', Syn.shift,
      Syn.subst_var, Fin.succ_one_eq_two, Fin.succ_zero_eq_one,
      subst_scalarData, subst_matrix, subst_subMat, ConciseIPRA.PTm.subst_zero, PTm.subst_add] using
      hLb.eqTrans ((qmul_congr (.eqRefl _) hBcell).eqTrans hRb.eqSymm)
  have hRsub : Δ ⊢[PRAAx] embed (cell (subMat (matMul A₂ B₂ M₂ K₂ N₂) zero c0₂ M₂ kN₂) (var 1) (var 0)) ≐
      embed (cell (matMul A₂ B₂ M₂ K₂ N₂) (var 1) (c0₂ + var 0)) :=
    embed_congr ((subMat_at (matMul A₂ B₂ M₂ K₂ N₂) zero c0₂ M₂ kN₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) (ipra_zero_add (var 1)) (.eqRefl _)))
  have hR : Δ ⊢[PRAAx] embed (cell (subMat (matMul A₂ B₂ M₂ K₂ N₂) zero c0₂ M₂ kN₂) (var 1) (var 0)) ≐
      GaussianRationalMatrixFiniteSums.scalarDot (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) K₂ (var 1) (c0₂ + var 0) :=
    hRsub.eqTrans (matMul_cell_embedding A₂ B₂ M₂ K₂ N₂ (var 1) (c0₂ + var 0) Prf.hyp1 hColN)
  have req := (embed_eq_iff (Γ := Δ) _ _).iffMp ((hL.eqTrans hSum).eqTrans hR.eqSymm)
  simpa only [Δ, S₂, A₂, B₂, M₂, K₂, c0₂, kN₂, N₂, Syn.shift, subst_matMul, subst_subMat,
    ConciseIPRA.PTm.subst_zero] using req

theorem matEq_blockLowerTri_of_subMat_zero (M p q : PTm n)
    (h : Γ ⊢[PRAAx] matEq (subMat M zero p p q) (zeroMat p q) p q) :
    Γ ⊢[PRAAx] matEq M
      (blockLowerTri (subMat M zero zero p p) (subMat M p zero q p) (subMat M p p q q) p q)
      (p + q) (p + q) := by
  refine matEq_intro M _ (p + q) (p + q) ?_
  let M₂ := Syn.shift (Syn.shift M)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] matEq (subMat M₂ zero p₂ p₂ q₂) (zeroMat p₂ q₂) p₂ q₂ := by
    simpa only [Δ, M₂, p₂, q₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, subst_subMat, subst_zeroMat, ConciseIPRA.PTm.subst_zero, Syn.shift] using
      h.shift.shift.wk.wk
  have req : Δ ⊢[PRAAx] rationalEq (cell M₂ (var 1) (var 0))
      (cell (blockLowerTri (subMat M₂ zero zero p₂ p₂) (subMat M₂ p₂ zero q₂ p₂)
        (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0)) := by
    refine .orE (lt_or_le (var 1) p₂) ?_ ?_
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δtl := lt (var 0) p₂ :: lt (var 1) p₂ :: Δ
        have hSub : Δtl ⊢[PRAAx] cell (subMat M₂ zero zero p₂ p₂) (var 1) (var 0) ≐
            cell M₂ (var 1) (var 0) :=
          subMat_zero_at M₂ p₂ p₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0
        have hBl : Δtl ⊢[PRAAx] cell (blockLowerTri (subMat M₂ zero zero p₂ p₂)
              (subMat M₂ p₂ zero q₂ p₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐
            cell (subMat M₂ zero zero p₂ p₂) (var 1) (var 0) :=
          blockLowerTri_tl _ _ _ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0
        exact rationalEq_of_eq (hSub.eqSymm.eqTrans hBl.eqSymm)
      · let Δtr := le p₂ (var 0) :: lt (var 1) p₂ :: Δ
        have hjq : Δtr ⊢[PRAAx] lt (PTm.monus (var 0) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        have hS : Δtr ⊢[PRAAx] cell (subMat M₂ zero p₂ p₂ q₂) (var 1) (PTm.monus (var 0) p₂) ≐
            cell M₂ (zero + var 1) (p₂ + PTm.monus (var 0) p₂) :=
          subMat_at M₂ zero p₂ p₂ q₂ (var 1) (PTm.monus (var 0) p₂) Prf.hyp0.wk hjq
        have hM : Δtr ⊢[PRAAx] cell (subMat M₂ zero p₂ p₂ q₂) (var 1) (PTm.monus (var 0) p₂) ≐
            cell M₂ (var 1) (var 0) :=
          hS.eqTrans (cell_congr (.eqRefl M₂) (ipra_zero_add (var 1))
            (eq_add_of_le (Γ := Δtr) Prf.hyp0).eqSymm)
        have hEqZ : Δtr ⊢[PRAAx] rationalEq
            (cell (subMat M₂ zero p₂ p₂ q₂) (var 1) (PTm.monus (var 0) p₂))
            (cell (zeroMat p₂ q₂) (var 1) (PTm.monus (var 0) p₂)) :=
          matEq_at h₂.wk.wk Prf.hyp0.wk hjq
        have hZ : Δtr ⊢[PRAAx] cell (zeroMat p₂ q₂) (var 1) (PTm.monus (var 0) p₂) ≐ scalarZero :=
          zeroMat_at p₂ q₂ (var 1) (PTm.monus (var 0) p₂) Prf.hyp0.wk hjq
        have hBl : Δtr ⊢[PRAAx] cell (blockLowerTri (subMat M₂ zero zero p₂ p₂)
              (subMat M₂ p₂ zero q₂ p₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐ scalarZero :=
          blockLowerTri_tr _ _ _ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact rationalEq_trans (rationalEq_of_eq hM.eqSymm)
          (rationalEq_trans hEqZ (rationalEq_of_eq (hZ.eqTrans hBl.eqSymm)))
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δbl := lt (var 0) p₂ :: le p₂ (var 1) :: Δ
        have hiq : Δbl ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        have hS : Δbl ⊢[PRAAx] cell (subMat M₂ p₂ zero q₂ p₂) (PTm.monus (var 1) p₂) (var 0) ≐
            cell M₂ (p₂ + PTm.monus (var 1) p₂) (zero + var 0) :=
          subMat_at M₂ p₂ zero q₂ p₂ (PTm.monus (var 1) p₂) (var 0) hiq Prf.hyp0
        have hM : Δbl ⊢[PRAAx] cell M₂ (var 1) (var 0) ≐
            cell (subMat M₂ p₂ zero q₂ p₂) (PTm.monus (var 1) p₂) (var 0) :=
          (cell_congr (.eqRefl M₂) (eq_add_of_le (Γ := Δbl) Prf.hyp0.wk)
            (ipra_zero_add (var 0)).eqSymm).eqTrans hS.eqSymm
        have hBl : Δbl ⊢[PRAAx] cell (blockLowerTri (subMat M₂ zero zero p₂ p₂)
              (subMat M₂ p₂ zero q₂ p₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐
            cell (subMat M₂ p₂ zero q₂ p₂) (PTm.monus (var 1) p₂) (var 0) :=
          blockLowerTri_bl _ _ _ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0
        exact rationalEq_of_eq (hM.eqTrans hBl.eqSymm)
      · let Δbr := le p₂ (var 0) :: le p₂ (var 1) :: Δ
        have hiq : Δbr ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        have hjq : Δbr ⊢[PRAAx] lt (PTm.monus (var 0) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        have hS : Δbr ⊢[PRAAx] cell (subMat M₂ p₂ p₂ q₂ q₂) (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) ≐
            cell M₂ (p₂ + PTm.monus (var 1) p₂) (p₂ + PTm.monus (var 0) p₂) :=
          subMat_at M₂ p₂ p₂ q₂ q₂ (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) hiq hjq
        have hM : Δbr ⊢[PRAAx] cell M₂ (var 1) (var 0) ≐
            cell (subMat M₂ p₂ p₂ q₂ q₂) (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) :=
          (cell_congr (.eqRefl M₂) (eq_add_of_le (Γ := Δbr) Prf.hyp0.wk)
            (eq_add_of_le (Γ := Δbr) Prf.hyp0)).eqTrans hS.eqSymm
        have hBl : Δbr ⊢[PRAAx] cell (blockLowerTri (subMat M₂ zero zero p₂ p₂)
              (subMat M₂ p₂ zero q₂ p₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐
            cell (subMat M₂ p₂ p₂ q₂ q₂) (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) :=
          blockLowerTri_br _ _ _ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact rationalEq_of_eq (hM.eqTrans hBl.eqSymm)
  simpa only [Δ, M₂, p₂, q₂, Syn.shift, subst_blockLowerTri, subst_subMat,
    ConciseIPRA.PTm.subst_zero, PTm.subst_add] using req

theorem matEq_blockUpperTri_of_subMat_zero (M p q : PTm n)
    (h : Γ ⊢[PRAAx] matEq (subMat M p zero q p) (zeroMat q p) q p) :
    Γ ⊢[PRAAx] matEq M
      (blockUpperTri (subMat M zero zero p p) (subMat M zero p p q) (subMat M p p q q) p q)
      (p + q) (p + q) := by
  refine matEq_intro M _ (p + q) (p + q) ?_
  let M₂ := Syn.shift (Syn.shift M)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] matEq (subMat M₂ p₂ zero q₂ p₂) (zeroMat q₂ p₂) q₂ p₂ := by
    simpa only [Δ, M₂, p₂, q₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, subst_subMat, subst_zeroMat, ConciseIPRA.PTm.subst_zero, Syn.shift] using
      h.shift.shift.wk.wk
  have req : Δ ⊢[PRAAx] rationalEq (cell M₂ (var 1) (var 0))
      (cell (blockUpperTri (subMat M₂ zero zero p₂ p₂) (subMat M₂ zero p₂ p₂ q₂)
        (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0)) := by
    refine .orE (lt_or_le (var 1) p₂) ?_ ?_
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δtl := lt (var 0) p₂ :: lt (var 1) p₂ :: Δ
        have hSub : Δtl ⊢[PRAAx] cell (subMat M₂ zero zero p₂ p₂) (var 1) (var 0) ≐
            cell M₂ (var 1) (var 0) :=
          subMat_zero_at M₂ p₂ p₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0
        have hBu : Δtl ⊢[PRAAx] cell (blockUpperTri (subMat M₂ zero zero p₂ p₂)
              (subMat M₂ zero p₂ p₂ q₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐
            cell (subMat M₂ zero zero p₂ p₂) (var 1) (var 0) :=
          blockUpperTri_tl _ _ _ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0
        exact rationalEq_of_eq (hSub.eqSymm.eqTrans hBu.eqSymm)
      · let Δtr := le p₂ (var 0) :: lt (var 1) p₂ :: Δ
        have hjq : Δtr ⊢[PRAAx] lt (PTm.monus (var 0) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        have hS : Δtr ⊢[PRAAx] cell (subMat M₂ zero p₂ p₂ q₂) (var 1) (PTm.monus (var 0) p₂) ≐
            cell M₂ (zero + var 1) (p₂ + PTm.monus (var 0) p₂) :=
          subMat_at M₂ zero p₂ p₂ q₂ (var 1) (PTm.monus (var 0) p₂) Prf.hyp0.wk hjq
        have hM : Δtr ⊢[PRAAx] cell M₂ (var 1) (var 0) ≐
            cell (subMat M₂ zero p₂ p₂ q₂) (var 1) (PTm.monus (var 0) p₂) :=
          (cell_congr (.eqRefl M₂) (ipra_zero_add (var 1)).eqSymm
            (eq_add_of_le (Γ := Δtr) Prf.hyp0)).eqTrans hS.eqSymm
        have hBu : Δtr ⊢[PRAAx] cell (blockUpperTri (subMat M₂ zero zero p₂ p₂)
              (subMat M₂ zero p₂ p₂ q₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐
            cell (subMat M₂ zero p₂ p₂ q₂) (var 1) (PTm.monus (var 0) p₂) :=
          blockUpperTri_tr _ _ _ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact rationalEq_of_eq (hM.eqTrans hBu.eqSymm)
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δbl := lt (var 0) p₂ :: le p₂ (var 1) :: Δ
        have hiq : Δbl ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        have hS : Δbl ⊢[PRAAx] cell (subMat M₂ p₂ zero q₂ p₂) (PTm.monus (var 1) p₂) (var 0) ≐
            cell M₂ (p₂ + PTm.monus (var 1) p₂) (zero + var 0) :=
          subMat_at M₂ p₂ zero q₂ p₂ (PTm.monus (var 1) p₂) (var 0) hiq Prf.hyp0
        have hM : Δbl ⊢[PRAAx] cell (subMat M₂ p₂ zero q₂ p₂) (PTm.monus (var 1) p₂) (var 0) ≐
            cell M₂ (var 1) (var 0) :=
          hS.eqTrans (cell_congr (.eqRefl M₂) (eq_add_of_le (Γ := Δbl) Prf.hyp0.wk).eqSymm
            (ipra_zero_add (var 0)))
        have hEqZ : Δbl ⊢[PRAAx] rationalEq
            (cell (subMat M₂ p₂ zero q₂ p₂) (PTm.monus (var 1) p₂) (var 0))
            (cell (zeroMat q₂ p₂) (PTm.monus (var 1) p₂) (var 0)) :=
          matEq_at h₂.wk.wk hiq Prf.hyp0
        have hZ : Δbl ⊢[PRAAx] cell (zeroMat q₂ p₂) (PTm.monus (var 1) p₂) (var 0) ≐ scalarZero :=
          zeroMat_at q₂ p₂ (PTm.monus (var 1) p₂) (var 0) hiq Prf.hyp0
        have hBu : Δbl ⊢[PRAAx] cell (blockUpperTri (subMat M₂ zero zero p₂ p₂)
              (subMat M₂ zero p₂ p₂ q₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐ scalarZero :=
          blockUpperTri_bl _ _ _ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0
        exact rationalEq_trans (rationalEq_of_eq hM.eqSymm)
          (rationalEq_trans hEqZ (rationalEq_of_eq (hZ.eqTrans hBu.eqSymm)))
      · let Δbr := le p₂ (var 0) :: le p₂ (var 1) :: Δ
        have hiq : Δbr ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        have hjq : Δbr ⊢[PRAAx] lt (PTm.monus (var 0) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        have hS : Δbr ⊢[PRAAx] cell (subMat M₂ p₂ p₂ q₂ q₂) (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) ≐
            cell M₂ (p₂ + PTm.monus (var 1) p₂) (p₂ + PTm.monus (var 0) p₂) :=
          subMat_at M₂ p₂ p₂ q₂ q₂ (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) hiq hjq
        have hM : Δbr ⊢[PRAAx] cell M₂ (var 1) (var 0) ≐
            cell (subMat M₂ p₂ p₂ q₂ q₂) (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) :=
          (cell_congr (.eqRefl M₂) (eq_add_of_le (Γ := Δbr) Prf.hyp0.wk)
            (eq_add_of_le (Γ := Δbr) Prf.hyp0)).eqTrans hS.eqSymm
        have hBu : Δbr ⊢[PRAAx] cell (blockUpperTri (subMat M₂ zero zero p₂ p₂)
              (subMat M₂ zero p₂ p₂ q₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂) (var 1) (var 0) ≐
            cell (subMat M₂ p₂ p₂ q₂ q₂) (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) :=
          blockUpperTri_br _ _ _ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact rationalEq_of_eq (hM.eqTrans hBu.eqSymm)
  simpa only [Δ, M₂, p₂, q₂, Syn.shift, subst_blockUpperTri, subst_subMat,
    ConciseIPRA.PTm.subst_zero, PTm.subst_add] using req

theorem matEq_identityMat_blockDiag (u c : PTm n) :
    Γ ⊢[PRAAx] matEq (identityMat (u + c)) (blockDiagMat (identityMat u) (identityMat c) u c)
      (u + c) (u + c) := by
  refine matEq_intro (identityMat (u + c)) _ (u + c) (u + c) ?_
  let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) (u₂ + c₂) :: lt (var 1) (u₂ + c₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have e : Δ ⊢[PRAAx] cell (identityMat (u₂ + c₂)) (var 1) (var 0) ≐
      cell (blockDiagMat (identityMat u₂) (identityMat c₂) u₂ c₂) (var 1) (var 0) := by
    refine .orE (lt_or_le (var 1) u₂) ?_ ?_
    · refine .orE (lt_or_le (var 0) u₂) ?_ ?_
      · let Δtl := lt (var 0) u₂ :: lt (var 1) u₂ :: Δ
        have hL : Δtl ⊢[PRAAx] cell (identityMat (u₂ + c₂)) (var 1) (var 0) ≐
            cell (identityMat u₂) (var 1) (var 0) := by
          refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
          · exact (identityMat_diag' (u₂ + c₂) (var 1) Prf.hyp1.wk.wk.wk).eqTrans
              (identityMat_diag' u₂ (var 1) Prf.hyp1.wk).eqSymm |> fun h =>
                (cell_congr (.eqRefl (identityMat (u₂ + c₂))) (.eqRefl (var 1)) Prf.hyp0.eqSymm).eqTrans
                  (h.eqTrans (cell_congr (.eqRefl (identityMat u₂)) (.eqRefl (var 1)) Prf.hyp0))
          · exact (identityMat_off (u₂ + c₂) (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0).eqTrans
              (identityMat_off u₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
        have hR : Δtl ⊢[PRAAx] cell (blockDiagMat (identityMat u₂) (identityMat c₂) u₂ c₂) (var 1) (var 0) ≐
            cell (identityMat u₂) (var 1) (var 0) :=
          blockDiagMat_tl (identityMat u₂) (identityMat c₂) u₂ c₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0
        exact hL.eqTrans hR.eqSymm
      · let Δtr := le u₂ (var 0) :: lt (var 1) u₂ :: Δ
        have hne : Δtr ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ var 0) :=
          .impI (lt_irrefl (var 1) _ (lt_of_lt_of_le Prf.hyp0.wk.wk (le_congr (.eqRefl _) Prf.hyp0.eqSymm Prf.hyp0.wk)))
        have hL : Δtr ⊢[PRAAx] cell (identityMat (u₂ + c₂)) (var 1) (var 0) ≐ scalarZero :=
          identityMat_off (u₂ + c₂) (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk.wk hne
        have hR : Δtr ⊢[PRAAx] cell (blockDiagMat (identityMat u₂) (identityMat c₂) u₂ c₂) (var 1) (var 0) ≐ scalarZero :=
          blockDiagMat_tr (identityMat u₂) (identityMat c₂) u₂ c₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact hL.eqTrans hR.eqSymm
    · refine .orE (lt_or_le (var 0) u₂) ?_ ?_
      · let Δbl := lt (var 0) u₂ :: le u₂ (var 1) :: Δ
        have hne : Δbl ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ var 0) :=
          .impI (lt_irrefl (var 0) _ (lt_of_lt_of_le Prf.hyp0.wk (le_congr (.eqRefl _) Prf.hyp0 Prf.hyp0.wk.wk)))
        have hL : Δbl ⊢[PRAAx] cell (identityMat (u₂ + c₂)) (var 1) (var 0) ≐ scalarZero :=
          identityMat_off (u₂ + c₂) (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk.wk hne
        have hR : Δbl ⊢[PRAAx] cell (blockDiagMat (identityMat u₂) (identityMat c₂) u₂ c₂) (var 1) (var 0) ≐ scalarZero :=
          blockDiagMat_bl (identityMat u₂) (identityMat c₂) u₂ c₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0
        exact hL.eqTrans hR.eqSymm
      · let Δbr := le u₂ (var 0) :: le u₂ (var 1) :: Δ
        have hiq : Δbr ⊢[PRAAx] lt (PTm.monus (var 1) u₂) c₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        have hjq : Δbr ⊢[PRAAx] lt (PTm.monus (var 0) u₂) c₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        have hL : Δbr ⊢[PRAAx] cell (identityMat (u₂ + c₂)) (var 1) (var 0) ≐
            cell (identityMat c₂) (PTm.monus (var 1) u₂) (PTm.monus (var 0) u₂) := by
          refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
          · let Δe := ((var 1 : PTm (n + 2)) ≐ var 0) :: Δbr
            have hmEq : Δe ⊢[PRAAx] PTm.monus (var 1) u₂ ≐ PTm.monus (var 0) u₂ :=
              ipra_monus_congr Prf.hyp0 (.eqRefl u₂)
            have h1 : Δe ⊢[PRAAx] cell (identityMat (u₂ + c₂)) (var 1) (var 0) ≐ scalarOne :=
              (identityMat_at (u₂ + c₂) (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk).eqTrans
                (condVal_one (isEq_of_eq Prf.hyp0))
            have h2 : Δe ⊢[PRAAx] cell (identityMat c₂) (PTm.monus (var 1) u₂) (PTm.monus (var 0) u₂) ≐ scalarOne :=
              (identityMat_at c₂ _ _ hiq.wk hjq.wk).eqTrans (condVal_one (isEq_of_eq hmEq))
            exact h1.eqTrans h2.eqSymm
          · let Δn := neg ((var 1 : PTm (n + 2)) ≐ var 0) :: Δbr
            have hneM : Δn ⊢[PRAAx] neg (PTm.monus (var 1) u₂ ≐ PTm.monus (var 0) u₂) := by
              let Δn' := (PTm.monus (var 1) u₂ ≐ PTm.monus (var 0) u₂) :: Δn
              refine .impI (.impE (Prf.hyp1 : Δn' ⊢[PRAAx] _) ?_)
              exact (eq_add_of_le (Prf.hyp0.wk.wk.wk : Δn' ⊢[PRAAx] le u₂ (var 1))).eqTrans
                ((congrAdd (.eqRefl u₂) (Prf.hyp0 : Δn' ⊢[PRAAx] _)).eqTrans
                  (eq_add_of_le (Prf.hyp0.wk.wk : Δn' ⊢[PRAAx] le u₂ (var 0))).eqSymm)
            have h1 : Δn ⊢[PRAAx] cell (identityMat (u₂ + c₂)) (var 1) (var 0) ≐ scalarZero :=
              identityMat_off (u₂ + c₂) (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0
            have h2 : Δn ⊢[PRAAx] cell (identityMat c₂) (PTm.monus (var 1) u₂) (PTm.monus (var 0) u₂) ≐ scalarZero :=
              identityMat_off c₂ _ _ hiq.wk hjq.wk hneM
            exact h1.eqTrans h2.eqSymm
        have hR : Δbr ⊢[PRAAx] cell (blockDiagMat (identityMat u₂) (identityMat c₂) u₂ c₂) (var 1) (var 0) ≐
            cell (identityMat c₂) (PTm.monus (var 1) u₂) (PTm.monus (var 0) u₂) :=
          blockDiagMat_br (identityMat u₂) (identityMat c₂) u₂ c₂ (var 1) (var 0)
            Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact hL.eqTrans hR.eqSymm
  simpa only [Δ, u₂, c₂, Syn.shift, subst_identityMat, subst_blockDiagMat, PTm.subst_add] using
    rationalEq_of_eq e

theorem matEq_eq_matNeg_of_matAdd_zero {A B M N : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matAdd A B M N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] matEq A (matNeg B M N) M N := by
  have h1 : Γ ⊢[PRAAx] matEq A (matAdd A (matAdd B (matNeg B M N) M N) M N) M N :=
    matEq_trans (matEq_symm (matAdd_zero_right A M N))
      (matEq_symm (RationalBlockTriangular.matAdd_congr_matEq (matEq_refl A M N) (matAdd_neg_cancel B M N)))
  have h2 : Γ ⊢[PRAAx] matEq (matAdd A (matAdd B (matNeg B M N) M N) M N)
      (matAdd (matAdd A B M N) (matNeg B M N) M N) M N :=
    matEq_symm (matAdd_assoc A B (matNeg B M N) M N)
  have h3 : Γ ⊢[PRAAx] matEq (matAdd (matAdd A B M N) (matNeg B M N) M N)
      (matAdd (zeroMat M N) (matNeg B M N) M N) M N :=
    RationalBlockTriangular.matAdd_congr_matEq h (matEq_refl (matNeg B M N) M N)
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matAdd_zero_left (matNeg B M N) M N)))

theorem matMul_left_inv_right (p S B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hSB : Γ ⊢[PRAAx] matEq (matMul S B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul B S m m m) (identityMat m) m m := by
  let Binv := ratSmithInv p B m
  have hBBinv : Γ ⊢[PRAAx] matEq (matMul B Binv m m m) (identityMat m) m m :=
    ratSmithInv_mul_right p B m hp hdet
  have hS_eq : Γ ⊢[PRAAx] matEq S Binv m m :=
    matEq_trans (matEq_symm (matMul_id_right S m m))
      (matEq_trans (matMul_congr_right S m m m (matEq_symm hBBinv))
        (matEq_trans (matEq_symm (matMul_assoc S B Binv m m m m))
          (matEq_trans (matMul_congr_left Binv m m m hSB) (matMul_id_left Binv m m))))
  exact matEq_trans (matMul_congr_right B m m m hS_eq) hBBinv

theorem ratSmithL_mul_bot_zero (p X N1 N2 : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (subMat (matMul (ratSmithL p X (N1 + N2) N1) X (N1 + N2) (N1 + N2) N1)
      N1 zero N2 N1) (zeroMat N2 N1) N2 N1 := by
  let L := ratSmithL p X (N1 + N2) N1
  let S := ratSmithS p X (N1 + N2) N1
  let R := ratSmithR p X (N1 + N2) N1
  let Rinv := ratSmithRinv p X (N1 + N2) N1
  have hRR : Γ ⊢[PRAAx] matEq (matMul R Rinv N1 N1 N1) (identityMat N1) N1 N1 :=
    (rat_local_smith_unimodular_right p X (N1 + N2) N1 hp).andE₂.andE₂.andE₁
  have hfac : Γ ⊢[PRAAx] matEq S (matMul (matMul L X (N1 + N2) (N1 + N2) N1) R (N1 + N2) N1 N1)
      (N1 + N2) N1 :=
    rat_local_smith_factorization p X (N1 + N2) N1 hp
  have hLX : Γ ⊢[PRAAx] matEq (matMul L X (N1 + N2) (N1 + N2) N1)
      (matMul S Rinv (N1 + N2) N1 N1) (N1 + N2) N1 :=
    matEq_trans (matEq_symm (matMul_id_right (matMul L X (N1 + N2) (N1 + N2) N1) (N1 + N2) N1))
      (matEq_trans (matMul_congr_right (matMul L X (N1 + N2) (N1 + N2) N1) (N1 + N2) N1 N1 (matEq_symm hRR))
        (matEq_trans (matEq_symm (matMul_assoc (matMul L X (N1 + N2) (N1 + N2) N1) R Rinv (N1 + N2) N1 N1 N1))
          (matMul_congr_left Rinv (N1 + N2) N1 N1 (matEq_symm hfac))))
  have hSbot : Γ ⊢[PRAAx] matEq (subMat S N1 zero N2 N1) (zeroMat N2 N1) N2 N1 := by
    refine matEq_intro _ (zeroMat N2 N1) N2 N1 ?_
    let p₂ := Syn.shift (Syn.shift p)
    let X₂ := Syn.shift (Syn.shift X)
    let N1₂ := Syn.shift (Syn.shift N1)
    let N2₂ := Syn.shift (Syn.shift N2)
    let S₂ := ratSmithS p₂ X₂ (N1₂ + N2₂) N1₂
    let Δ := lt (var 0) N1₂ :: lt (var 1) N2₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hSum : Δ ⊢[PRAAx] lt (N1₂ + var 1) (N1₂ + N2₂) := ipra_add_lt_add_left Prf.hyp1
    have hne : Δ ⊢[PRAAx] neg (N1₂ + var 1 ≐ var 0) := by
      let Δ' := (N1₂ + var 1 ≐ var 0) :: Δ
      refine .impI (lt_irrefl (var 0) _ (lt_of_lt_of_le (Prf.hyp1 : Δ' ⊢[PRAAx] lt (var 0) N1₂)
        (le_congr (.eqRefl N1₂) (Prf.hyp0 : Δ' ⊢[PRAAx] _) (ipra_le_add_right (Γ := Δ') N1₂ (var 1)))))
    have hSub : Δ ⊢[PRAAx] cell (subMat S₂ N1₂ zero N2₂ N1₂) (var 1) (var 0) ≐
        cell S₂ (N1₂ + var 1) (var 0) :=
      (subMat_at S₂ N1₂ zero N2₂ N1₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
        (cell_congr (.eqRefl S₂) (.eqRefl _) (ipra_zero_add (var 0)))
    have hS0 : Δ ⊢[PRAAx] rationalEq (cell S₂ (N1₂ + var 1) (var 0)) scalarZero :=
      rat_local_smith_off_diag_zero p₂ X₂ (N1₂ + N2₂) N1₂ (N1₂ + var 1) (var 0) hp₂ hSum Prf.hyp0 hne
    have hZ0 : Δ ⊢[PRAAx] cell (zeroMat N2₂ N1₂) (var 1) (var 0) ≐ scalarZero :=
      zeroMat_at N2₂ N1₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have req : Δ ⊢[PRAAx] rationalEq (cell (subMat S₂ N1₂ zero N2₂ N1₂) (var 1) (var 0))
        (cell (zeroMat N2₂ N1₂) (var 1) (var 0)) :=
      rationalEq_trans (rationalEq_of_eq hSub) (rationalEq_trans hS0 (rationalEq_of_eq hZ0.eqSymm))
    simpa only [Δ, S₂, p₂, X₂, N1₂, N2₂, S, Syn.shift, subst_subMat, subst_ratSmithS,
      subst_zeroMat, ConciseIPRA.PTm.subst_zero, PTm.subst_add] using req
  have h1 : Γ ⊢[PRAAx] matEq (subMat (matMul L X (N1 + N2) (N1 + N2) N1) N1 zero N2 N1)
      (subMat (matMul S Rinv (N1 + N2) N1 N1) N1 zero N2 N1) N2 N1 :=
    matEq_subMat (le_refl (N1 + N2)) (le_congr (ipra_zero_add N1).eqSymm (.eqRefl N1) (le_refl N1)) hLX
  have h2 : Γ ⊢[PRAAx] matEq (subMat (matMul S Rinv (N1 + N2) N1 N1) N1 zero N2 N1)
      (matMul (subMat S N1 zero N2 N1) Rinv N2 N1 N1) N2 N1 :=
    matEq_symm (matMul_subMat_rows S Rinv N1 N2 (N1 + N2) N1 N1 (le_refl (N1 + N2)))
  have h3 : Γ ⊢[PRAAx] matEq (matMul (subMat S N1 zero N2 N1) Rinv N2 N1 N1)
      (matMul (zeroMat N2 N1) Rinv N2 N1 N1) N2 N1 :=
    matMul_congr_left Rinv N2 N1 N1 hSbot
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matMul_zero_left N2 N1 N1 Rinv)))

theorem matMul_shiftPerm_swap_top (A p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (matMul (shiftPermMat p q) A (p + q) (p + q) N) zero zero q N)
      (subMat A p zero q N) q N := by
  refine matEq_intro _ _ q N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) q₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hiSum : Δ ⊢[PRAAx] lt (var 1) (p₂ + q₂) :=
    lt_congr (.eqRefl _) (ipra_add_comm q₂ p₂) (lt_of_lt_of_le Prf.hyp1 (ipra_le_add_right q₂ p₂))
  have hSubL : Δ ⊢[PRAAx]
      cell (subMat (matMul (shiftPermMat p₂ q₂) A₂ (p₂ + q₂) (p₂ + q₂) N₂) zero zero q₂ N₂) (var 1) (var 0) ≐
      cell (matMul (shiftPermMat p₂ q₂) A₂ (p₂ + q₂) (p₂ + q₂) N₂) (var 1) (var 0) :=
    subMat_zero_at _ q₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hPerm : Δ ⊢[PRAAx]
      rationalEq (cell (matMul (shiftPermMat p₂ q₂) A₂ (p₂ + q₂) (p₂ + q₂) N₂) (var 1) (var 0))
        (cell A₂ (shiftPermIdx p₂ q₂ (var 1)) (var 0)) :=
    matMul_shiftPerm_left A₂ p₂ q₂ N₂ (var 1) (var 0) hiSum Prf.hyp0
  have hIdx : Δ ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 1) ≐ p₂ + var 1 :=
    shiftPermIdx_lt p₂ q₂ (var 1) Prf.hyp1
  have hSubR : Δ ⊢[PRAAx] cell (subMat A₂ p₂ zero q₂ N₂) (var 1) (var 0) ≐
      cell A₂ (p₂ + var 1) (var 0) :=
    (subMat_at A₂ p₂ zero q₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl A₂) (.eqRefl _) (ipra_zero_add (var 0)))
  have req : Δ ⊢[PRAAx] rationalEq
      (cell (subMat (matMul (shiftPermMat p₂ q₂) A₂ (p₂ + q₂) (p₂ + q₂) N₂) zero zero q₂ N₂) (var 1) (var 0))
      (cell (subMat A₂ p₂ zero q₂ N₂) (var 1) (var 0)) :=
    rationalEq_trans (rationalEq_of_eq hSubL)
      (rationalEq_trans hPerm (rationalEq_of_eq ((cell_congr (.eqRefl A₂) hIdx (.eqRefl (var 0))).eqTrans hSubR.eqSymm)))
  simpa only [Δ, A₂, p₂, q₂, N₂, Syn.shift, subst_subMat, subst_matMul, subst_shiftPermMat,
    ConciseIPRA.PTm.subst_zero, PTm.subst_add] using req

theorem matMul_shiftPerm_swap_bot (A p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (matMul (shiftPermMat p q) A (p + q) (p + q) N) q zero p N)
      (subMat A zero zero p N) p N := by
  refine matEq_intro _ _ p N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) p₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hqSum : Δ ⊢[PRAAx] lt (q₂ + var 1) (p₂ + q₂) :=
    lt_congr (.eqRefl _) (ipra_add_comm q₂ p₂) (ipra_add_lt_add_left Prf.hyp1)
  have hSubL : Δ ⊢[PRAAx]
      cell (subMat (matMul (shiftPermMat p₂ q₂) A₂ (p₂ + q₂) (p₂ + q₂) N₂) q₂ zero p₂ N₂) (var 1) (var 0) ≐
      cell (matMul (shiftPermMat p₂ q₂) A₂ (p₂ + q₂) (p₂ + q₂) N₂) (q₂ + var 1) (var 0) :=
    (subMat_at _ q₂ zero p₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) (.eqRefl _) (ipra_zero_add (var 0)))
  have hPerm : Δ ⊢[PRAAx]
      rationalEq (cell (matMul (shiftPermMat p₂ q₂) A₂ (p₂ + q₂) (p₂ + q₂) N₂) (q₂ + var 1) (var 0))
        (cell A₂ (shiftPermIdx p₂ q₂ (q₂ + var 1)) (var 0)) :=
    matMul_shiftPerm_left A₂ p₂ q₂ N₂ (q₂ + var 1) (var 0) hqSum Prf.hyp0
  have hIdx : Δ ⊢[PRAAx] shiftPermIdx p₂ q₂ (q₂ + var 1) ≐ var 1 :=
    (shiftPermIdx_ge p₂ q₂ (q₂ + var 1) (ipra_le_add_right q₂ (var 1))).eqTrans
      (ipra_monus_add_left q₂ (var 1))
  have hSubR : Δ ⊢[PRAAx] cell (subMat A₂ zero zero p₂ N₂) (var 1) (var 0) ≐
      cell A₂ (var 1) (var 0) :=
    subMat_zero_at A₂ p₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have req : Δ ⊢[PRAAx] rationalEq
      (cell (subMat (matMul (shiftPermMat p₂ q₂) A₂ (p₂ + q₂) (p₂ + q₂) N₂) q₂ zero p₂ N₂) (var 1) (var 0))
      (cell (subMat A₂ zero zero p₂ N₂) (var 1) (var 0)) :=
    rationalEq_trans (rationalEq_of_eq hSubL)
      (rationalEq_trans hPerm (rationalEq_of_eq ((cell_congr (.eqRefl A₂) hIdx (.eqRefl (var 0))).eqTrans hSubR.eqSymm)))
  simpa only [Δ, A₂, p₂, q₂, N₂, Syn.shift, subst_subMat, subst_matMul, subst_shiftPermMat,
    ConciseIPRA.PTm.subst_zero, PTm.subst_add] using req

theorem matEq_shiftPerm_vcat (A B p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (shiftPermMat p q) (vcatMat A B p q N) (p + q) (p + q) N)
      (vcatMat B A q p N) (q + p) N := by
  refine matEq_intro _ _ (q + p) N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let N₂ := Syn.shift (Syn.shift N)
  let V₂ := vcatMat A₂ B₂ p₂ q₂ N₂
  let Δ := lt (var 0) N₂ :: lt (var 1) (q₂ + p₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hiPQ : Δ ⊢[PRAAx] lt (var 1) (p₂ + q₂) :=
    lt_congr (.eqRefl _) (ipra_add_comm q₂ p₂) Prf.hyp1
  have hPerm : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (shiftPermMat p₂ q₂) V₂ (p₂ + q₂) (p₂ + q₂) N₂) (var 1) (var 0))
      (cell V₂ (shiftPermIdx p₂ q₂ (var 1)) (var 0)) :=
    matMul_shiftPerm_left V₂ p₂ q₂ N₂ (var 1) (var 0) hiPQ Prf.hyp0
  have hSide : Δ ⊢[PRAAx] rationalEq (cell V₂ (shiftPermIdx p₂ q₂ (var 1)) (var 0))
      (cell (vcatMat B₂ A₂ q₂ p₂ N₂) (var 1) (var 0)) := by
    refine .orE (lt_or_le (var 1) q₂) ?_ ?_
    · let Δt := lt (var 1) q₂ :: Δ
      have hIdx : Δt ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 1) ≐ p₂ + var 1 :=
        shiftPermIdx_lt p₂ q₂ (var 1) Prf.hyp0
      have hiSum : Δt ⊢[PRAAx] lt (p₂ + var 1) (p₂ + q₂) := ipra_add_lt_add_left Prf.hyp0
      have hV : Δt ⊢[PRAAx] cell V₂ (shiftPermIdx p₂ q₂ (var 1)) (var 0) ≐
          cell B₂ (PTm.monus (p₂ + var 1) p₂) (var 0) :=
        (cell_congr (.eqRefl V₂) hIdx (.eqRefl (var 0))).eqTrans
          (vcatMat_bot A₂ B₂ p₂ q₂ N₂ (p₂ + var 1) (var 0)
            (ipra_le_add_right p₂ (var 1)) hiSum Prf.hyp0.wk)
      have hB : Δt ⊢[PRAAx] cell (vcatMat B₂ A₂ q₂ p₂ N₂) (var 1) (var 0) ≐
          cell B₂ (var 1) (var 0) :=
        vcatMat_top B₂ A₂ q₂ p₂ N₂ (var 1) (var 0) Prf.hyp0 Prf.hyp0.wk
      exact rationalEq_of_eq (hV.eqTrans
        ((cell_congr (.eqRefl B₂) (ipra_monus_add_left p₂ (var 1)) (.eqRefl (var 0))).eqTrans hB.eqSymm))
    · let Δb := le q₂ (var 1) :: Δ
      have hip : Δb ⊢[PRAAx] lt (PTm.monus (var 1) q₂) p₂ :=
        ipra_add_monus_lt Prf.hyp0 Prf.hyp1.wk
      have hIdx : Δb ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 1) ≐ PTm.monus (var 1) q₂ :=
        shiftPermIdx_ge p₂ q₂ (var 1) Prf.hyp0
      have hV : Δb ⊢[PRAAx] cell V₂ (shiftPermIdx p₂ q₂ (var 1)) (var 0) ≐
          cell A₂ (PTm.monus (var 1) q₂) (var 0) :=
        (cell_congr (.eqRefl V₂) hIdx (.eqRefl (var 0))).eqTrans
          (vcatMat_top A₂ B₂ p₂ q₂ N₂ (PTm.monus (var 1) q₂) (var 0) hip Prf.hyp0.wk)
      have hA : Δb ⊢[PRAAx] cell (vcatMat B₂ A₂ q₂ p₂ N₂) (var 1) (var 0) ≐
          cell A₂ (PTm.monus (var 1) q₂) (var 0) :=
        vcatMat_bot B₂ A₂ q₂ p₂ N₂ (var 1) (var 0) Prf.hyp0 Prf.hyp1.wk Prf.hyp0.wk
      exact rationalEq_of_eq (hV.eqTrans hA.eqSymm)
  simpa only [Δ, V₂, A₂, B₂, p₂, q₂, N₂, Syn.shift, subst_matMul, subst_shiftPermMat,
    subst_vcatMat, PTm.subst_add] using rationalEq_trans hPerm hSide

private theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N := by
  refine matEq_intro A B M N ?_
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] Syn.shift (Syn.shift A) ≐ Syn.shift (Syn.shift B) := by
    simpa only [Δ, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq, Syn.shift] using
      h.shift.shift.wk.wk
  exact rationalEq_of_eq (cell_congr h₂ (.eqRefl (var 1)) (.eqRefl (var 0)))

private theorem integralRect_congr_dims {p A M M' N N' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p A M' N' := by
  refine integralRect_intro p A M' N' ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let M'₂ := Syn.shift (Syn.shift M')
  let N₂ := Syn.shift (Syn.shift N)
  let N'₂ := Syn.shift (Syn.shift N')
  let Δ := lt (var 0) N'₂ :: lt (var 1) M'₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] M₂ ≐ M'₂ := by
    simpa only [Δ, M₂, M'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] N₂ ≐ N'₂ := by
    simpa only [Δ, N₂, N'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hN.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ M₂ N₂ := by
    simpa only [Δ, p₂, A₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := lt_congr (.eqRefl (var 1)) hM₂.eqSymm Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := lt_congr (.eqRefl (var 0)) hN₂.eqSymm Prf.hyp0
  exact integralRect_at hA₂ hi hj

private theorem matEq_congr_dims {A B M M' N N' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hAB : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq A B M' N' := by
  refine matEq_intro A B M' N' ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let M'₂ := Syn.shift (Syn.shift M')
  let N₂ := Syn.shift (Syn.shift N)
  let N'₂ := Syn.shift (Syn.shift N')
  let Δ := lt (var 0) N'₂ :: lt (var 1) M'₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] M₂ ≐ M'₂ := by
    simpa only [Δ, M₂, M'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] N₂ ≐ N'₂ := by
    simpa only [Δ, N₂, N'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hN.shift.shift.wk.wk
  have hAB₂ : Δ ⊢[PRAAx] matEq A₂ B₂ M₂ N₂ := by
    simpa only [Δ, A₂, B₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, Syn.shift] using hAB.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := lt_congr (.eqRefl (var 1)) hM₂.eqSymm Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := lt_congr (.eqRefl (var 0)) hN₂.eqSymm Prf.hyp0
  exact matEq_at hAB₂ hi hj

private theorem matAdd_hcatMat (A1 A2 B1 B2 M u c : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (hcatMat A1 A2 M u c) (hcatMat B1 B2 M u c) M (u + c))
      (hcatMat (matAdd A1 B1 M u) (matAdd A2 B2 M c) M u c) M (u + c) := by
  refine matEq_intro _ _ M (u + c) ?_
  let A1₂ := Syn.shift (Syn.shift A1)
  let A2₂ := Syn.shift (Syn.shift A2)
  let B1₂ := Syn.shift (Syn.shift B1)
  let B2₂ := Syn.shift (Syn.shift B2)
  let M₂ := Syn.shift (Syn.shift M)
  let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) (u₂ + c₂) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hLsum : Δ ⊢[PRAAx]
      cell (matAdd (hcatMat A1₂ A2₂ M₂ u₂ c₂) (hcatMat B1₂ B2₂ M₂ u₂ c₂) M₂ (u₂ + c₂)) (var 1) (var 0) ≐
      add (cell (hcatMat A1₂ A2₂ M₂ u₂ c₂) (var 1) (var 0))
        (cell (hcatMat B1₂ B2₂ M₂ u₂ c₂) (var 1) (var 0)) :=
    matAdd_at (hcatMat A1₂ A2₂ M₂ u₂ c₂) (hcatMat B1₂ B2₂ M₂ u₂ c₂) M₂ (u₂ + c₂)
      (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have eq : Δ ⊢[PRAAx]
      cell (matAdd (hcatMat A1₂ A2₂ M₂ u₂ c₂) (hcatMat B1₂ B2₂ M₂ u₂ c₂) M₂ (u₂ + c₂)) (var 1) (var 0) ≐
      cell (hcatMat (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂) (var 1) (var 0) := by
    refine .orE (lt_or_le (var 0) u₂) ?_ ?_
    · let Δl := lt (var 0) u₂ :: Δ
      have hA : Δl ⊢[PRAAx] cell (hcatMat A1₂ A2₂ M₂ u₂ c₂) (var 1) (var 0) ≐ cell A1₂ (var 1) (var 0) :=
        hcatMat_left A1₂ A2₂ M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      have hB : Δl ⊢[PRAAx] cell (hcatMat B1₂ B2₂ M₂ u₂ c₂) (var 1) (var 0) ≐ cell B1₂ (var 1) (var 0) :=
        hcatMat_left B1₂ B2₂ M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      have hR1 : Δl ⊢[PRAAx]
          cell (hcatMat (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂) (var 1) (var 0) ≐
          cell (matAdd A1₂ B1₂ M₂ u₂) (var 1) (var 0) :=
        hcatMat_left (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂ (var 1) (var 0)
          Prf.hyp1.wk Prf.hyp0
      have hR2 : Δl ⊢[PRAAx] cell (matAdd A1₂ B1₂ M₂ u₂) (var 1) (var 0) ≐
          add (cell A1₂ (var 1) (var 0)) (cell B1₂ (var 1) (var 0)) :=
        matAdd_at A1₂ B1₂ M₂ u₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      exact hLsum.wk.eqTrans ((add_congr hA hB).eqTrans (hR1.eqTrans hR2).eqSymm)
    · let Δr := le u₂ (var 0) :: Δ
      have hjc : Δr ⊢[PRAAx] lt (PTm.monus (var 0) u₂) c₂ :=
        ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk
      have hA : Δr ⊢[PRAAx] cell (hcatMat A1₂ A2₂ M₂ u₂ c₂) (var 1) (var 0) ≐
          cell A2₂ (var 1) (PTm.monus (var 0) u₂) :=
        hcatMat_right A1₂ A2₂ M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
      have hB : Δr ⊢[PRAAx] cell (hcatMat B1₂ B2₂ M₂ u₂ c₂) (var 1) (var 0) ≐
          cell B2₂ (var 1) (PTm.monus (var 0) u₂) :=
        hcatMat_right B1₂ B2₂ M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
      have hR1 : Δr ⊢[PRAAx]
          cell (hcatMat (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂) (var 1) (var 0) ≐
          cell (matAdd A2₂ B2₂ M₂ c₂) (var 1) (PTm.monus (var 0) u₂) :=
        hcatMat_right (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂ (var 1) (var 0)
          Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
      have hR2 : Δr ⊢[PRAAx] cell (matAdd A2₂ B2₂ M₂ c₂) (var 1) (PTm.monus (var 0) u₂) ≐
          add (cell A2₂ (var 1) (PTm.monus (var 0) u₂)) (cell B2₂ (var 1) (PTm.monus (var 0) u₂)) :=
        matAdd_at A2₂ B2₂ M₂ c₂ (var 1) (PTm.monus (var 0) u₂) Prf.hyp1.wk hjc
      exact hLsum.wk.eqTrans ((add_congr hA hB).eqTrans (hR1.eqTrans hR2).eqSymm)
  simpa only [Δ, A1₂, A2₂, B1₂, B2₂, M₂, u₂, c₂, Syn.shift, subst_matAdd, subst_hcatMat,
    PTm.subst_add] using rationalEq_of_eq eq

private theorem matMul_hcat_vcat_id_right (C1 C2L C2R A1 A2 P N u c : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (hcatMat C1 (hcatMat C2L C2R P u c) P N (u + c))
        (vcatMat (hcatMat A1 A2 N u c) (identityMat (u + c)) N (u + c) (u + c))
        P (N + (u + c)) (u + c))
      (hcatMat (matAdd (matMul C1 A1 P N u) C2L P u)
        (matAdd (matMul C1 A2 P N c) C2R P c) P u c)
      P (u + c) := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat C1 (hcatMat C2L C2R P u c)
    (hcatMat A1 A2 N u c) (identityMat (u + c)) P N (u + c) (u + c)
  have p2 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
    (matMul_hcat_right C1 A1 A2 P N u c)
    (matMul_id_right (hcatMat C2L C2R P u c) P (u + c))
  exact matEq_trans p1 (matEq_trans p2 (matAdd_hcatMat (matMul C1 A1 P N u) (matMul C1 A2 P N c) C2L C2R P u c))

private theorem matEq_subMat_hcat_left_gen (A B r0 m M u c : PTm n)
    (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M u c) r0 zero m u) (subMat A r0 zero m u) m u := by
  refine matEq_intro _ _ m u ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let r0₂ := Syn.shift (Syn.shift r0)
  let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M)
  let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) u₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r0₂ + m₂) M₂ := by
    simpa only [Δ, r0₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hRowM : Δ ⊢[PRAAx] lt (r0₂ + var 1) M₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂
  have hL : Δ ⊢[PRAAx] cell (subMat (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ zero m₂ u₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (var 0) :=
    (subMat_at (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ zero m₂ u₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) (.eqRefl _) (ipra_zero_add (var 0)))
  have hMid : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (var 0) ≐
      cell A₂ (r0₂ + var 1) (var 0) :=
    hcatMat_left A₂ B₂ M₂ u₂ c₂ (r0₂ + var 1) (var 0) hRowM Prf.hyp0
  have hR : Δ ⊢[PRAAx] cell (subMat A₂ r0₂ zero m₂ u₂) (var 1) (var 0) ≐
      cell A₂ (r0₂ + var 1) (var 0) :=
    (subMat_at A₂ r0₂ zero m₂ u₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl A₂) (.eqRefl _) (ipra_zero_add (var 0)))
  simpa only [Δ, A₂, B₂, r0₂, m₂, M₂, u₂, c₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq (hL.eqTrans (hMid.eqTrans hR.eqSymm))

private theorem matEq_subMat_hcat_right_gen (A B r0 m M u c : PTm n)
    (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M u c) r0 u m c) (subMat B r0 zero m c) m c := by
  refine matEq_intro _ _ m c ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let r0₂ := Syn.shift (Syn.shift r0)
  let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M)
  let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) c₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r0₂ + m₂) M₂ := by
    simpa only [Δ, r0₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hRowM : Δ ⊢[PRAAx] lt (r0₂ + var 1) M₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂
  have hL : Δ ⊢[PRAAx] cell (subMat (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ u₂ m₂ c₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (u₂ + var 0) :=
    subMat_at (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ u₂ m₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hMid : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (u₂ + var 0) ≐
      cell B₂ (r0₂ + var 1) (PTm.monus (u₂ + var 0) u₂) :=
    hcatMat_right A₂ B₂ M₂ u₂ c₂ (r0₂ + var 1) (u₂ + var 0)
      hRowM (ipra_le_add_right u₂ (var 0)) (ipra_add_lt_add_left Prf.hyp0)
  have hMid' : Δ ⊢[PRAAx] cell B₂ (r0₂ + var 1) (PTm.monus (u₂ + var 0) u₂) ≐
      cell B₂ (r0₂ + var 1) (var 0) :=
    cell_congr (.eqRefl B₂) (.eqRefl _) (ipra_monus_add_left u₂ (var 0))
  have hR : Δ ⊢[PRAAx] cell (subMat B₂ r0₂ zero m₂ c₂) (var 1) (var 0) ≐
      cell B₂ (r0₂ + var 1) (var 0) :=
    (subMat_at B₂ r0₂ zero m₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl B₂) (.eqRefl _) (ipra_zero_add (var 0)))
  simpa only [Δ, A₂, B₂, r0₂, m₂, M₂, u₂, c₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero] using
    rationalEq_of_eq (hL.eqTrans (hMid.eqTrans (hMid'.eqTrans hR.eqSymm)))

private theorem isDiagMat_subMat_ratSmithS (p A M u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (huM : Γ ⊢[PRAAx] le u M) :
    Γ ⊢[PRAAx] isDiagMat (subMat (ratSmithS p A M u) zero zero u u) u := by
  refine isDiagMat_intro (subMat (ratSmithS p A M u) zero zero u u) u ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let u₂ := Syn.shift (Syn.shift u)
  let S₂ := ratSmithS p₂ A₂ M₂ u₂
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) u₂ :: lt (var 1) u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk.wk
  have huM₂ : Δ ⊢[PRAAx] le u₂ M₂ := by
    simpa only [Δ, u₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      huM.shift.shift.wk.wk.wk
  have hiM : Δ ⊢[PRAAx] lt (var 1) M₂ := lt_of_lt_of_le Prf.hyp1.wk huM₂
  have hS0 := rat_local_smith_off_diag_zero p₂ A₂ M₂ u₂ (var 1) (var 0) hp₂ hiM Prf.hyp1 Prf.hyp0
  have hsub : Δ ⊢[PRAAx] rationalEq (cell (subMat S₂ zero zero u₂ u₂) (var 1) (var 0))
      (cell S₂ (var 1) (var 0)) :=
    rationalEq_of_eq (subMat_zero_at (Γ := Δ) S₂ u₂ u₂ (var 1) (var 0)
      (Prf.hyp1 : (lt (var 0) u₂ :: lt (var 1) u₂ :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] _).wk
      Prf.hyp1)
  simpa only [Δ, p₂, A₂, M₂, u₂, S₂, Syn.shift, subst_subMat, subst_ratSmithS,
    ConciseIPRA.PTm.subst_zero] using rationalEq_trans hsub hS0

private theorem integral_ratio_mul_inv (p : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (multiply (ratio p k.neg k.pos) (ratio p k.pos k.neg)) := by
  let s1 := ratio p k.neg k.pos
  let s2 := ratio p k.pos k.neg
  refine integral_of_nonnegative p (multiply s1 s2) hp (multiply_guard s1 s2) (.impI ?_)
  let Δ := nonzero (multiply s1 s2) :: Γ
  have hp' : Δ ⊢[PRAAx] prime p := hp.wk
  have v1 := value_ratio p k.neg k.pos hp'
  have v2 := value_ratio p k.pos k.neg hp'
  have vm := value_multiply p s1 s2 hp' v1.andE₁ v2.andE₁
  have hz : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat zero) (value p (multiply s1 s2)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq v1.andE₂
    have e2 := ZT.toZ_eq v2.andE₂
    have em := ZT.toZ_eq vm.andE₂
    rw [ZT.toZ_ofNat]
    rw [ZT.toZ_add] at em
    rw [em, e1, e2]
    simp only [ZT.toZ, LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  exact zle_congr (zt_eq_refl _) hz (zle_refl (ZT.ofNat zero))

private theorem integral_scale_pos_of_ge {p x : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero x) (hle : Γ ⊢[PRAAx] zle (value p x) k) :
    Γ ⊢[PRAAx] integral p (multiply (ratio p k.pos k.neg) (reciprocal x)) := by
  let s := ratio p k.pos k.neg
  refine integral_of_nonnegative p (multiply s (reciprocal x)) hp (multiply_guard s (reciprocal x)) (.impI ?_)
  let Δ := nonzero (multiply s (reciprocal x)) :: Γ
  have hp' : Δ ⊢[PRAAx] prime p := hp.wk
  have vr := value_ratio p k.pos k.neg hp'
  have vrec := value_reciprocal p x hp' hx.wk
  have vm := value_multiply p s (reciprocal x) hp' vr.andE₁ vrec.andE₁
  have hsub : Δ ⊢[PRAAx] zle (k + (-k)) (k + (-value p x)) := zle_add (zle_refl k) (zle_neg hle.wk)
  have hL : Δ ⊢[PRAAx] ZT.eq (k + (-k)) (ZT.ofNat zero) := by
    refine ZT.derive ?_
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  have hR : Δ ⊢[PRAAx] ZT.eq (k + (-value p x)) (value p (multiply s (reciprocal x))) := by
    refine ZT.derive ?_
    have er := ZT.toZ_eq vr.andE₂
    have erec := ZT.toZ_eq vrec.andE₂
    have em := ZT.toZ_eq vm.andE₂
    rw [ZT.toZ_add] at em
    rw [ZT.toZ_neg] at erec
    dsimp only [s] at em
    rw [ZT.toZ_add, ZT.toZ_neg, em, er, erec]
  exact zle_congr hL hR hsub

private theorem fullColRank_identityMat (p N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] hasFullColRank p (identityMat N) N N := by
  have hdetEq : Γ ⊢[PRAAx] rationalEq (determinant (matMul (identityMat N) (identityMat N) N N N) N)
      scalarOne :=
    rationalEq_trans
      (determinant_congr_matEq _ (identityMat N) N (matMul_id_left (identityMat N) N N))
      (determinant_identityMat N)
  have hnz := nonzero_of_rationalEq (value_one p hp).andE₁ hdetEq
  exact fullColRank_of_witness p (identityMat N) (identityMat N) N N hp (le_refl N)
    (integralRect_identityMat p N hp) hnz

private theorem rowLatticeVal_vcat_swap_half (p A B M1 M2 N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le N (M1 + M2)) (hN2 : Γ ⊢[PRAAx] le N (M2 + M1))
    (hrank : Γ ⊢[PRAAx] hasFullColRank p (vcatMat A B M1 M2 N) (M1 + M2) N) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat B A M2 M1 N) (M2 + M1) N ⋏
      zle (rowLatticeVal p (vcatMat B A M2 M1 N) (M2 + M1) N)
        (rowLatticeVal p (vcatMat A B M1 M2 N) (M1 + M2) N) := by
  let E := shiftPermMat M2 M1
  have hEint : Γ ⊢[PRAAx] integralRect p E (M1 + M2) (M2 + M1) := by
    have hP := integralRect_shiftPermMat p M2 M1 hp
    refine integralRect_intro p E (M1 + M2) (M2 + M1) ?_
    let p₂ := Syn.shift (Syn.shift p)
    let M1₂ := Syn.shift (Syn.shift M1)
    let M2₂ := Syn.shift (Syn.shift M2)
    let Δ := lt (var 0) (M2₂ + M1₂) :: lt (var 1) (M1₂ + M2₂) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hP₂ : Δ ⊢[PRAAx] integralRect p₂ (shiftPermMat M2₂ M1₂) (M2₂ + M1₂) (M2₂ + M1₂) := by
      simpa only [Δ, p₂, M1₂, M2₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, subst_shiftPermMat, PTm.subst_add, Syn.shift] using hP.shift.shift.wk.wk
    have hi : Δ ⊢[PRAAx] lt (var 1) (M2₂ + M1₂) :=
      lt_congr (.eqRefl _) (ipra_add_comm M1₂ M2₂) Prf.hyp1
    have hc := integralRect_at hP₂ hi Prf.hyp0
    simpa only [Δ, E, p₂, M1₂, M2₂, Syn.shift, subst_shiftPermMat, PTm.subst_add] using hc
  have hDimEq : Γ ⊢[PRAAx] matMul E (vcatMat B A M2 M1 N) (M2 + M1) (M2 + M1) N ≐
      matMul E (vcatMat B A M2 M1 N) (M1 + M2) (M2 + M1) N :=
    matMul_congr (.eqRefl E) (.eqRefl _) (ipra_add_comm M2 M1) (.eqRefl _) (.eqRefl _)
  have hSwap : Γ ⊢[PRAAx] _ := matEq_shiftPerm_vcat B A M2 M1 N
  have hEq : Γ ⊢[PRAAx] matEq (vcatMat A B M1 M2 N)
      (matMul E (vcatMat B A M2 M1 N) (M1 + M2) (M2 + M1) N) (M1 + M2) N :=
    matEq_trans (matEq_symm hSwap) (matEq_of_eq hDimEq)
  exact rowLatticeVal_antitone p (vcatMat A B M1 M2 N) (vcatMat B A M2 M1 N) E
    (M1 + M2) (M2 + M1) N hp hN1 hN2 hEint hEq hrank

theorem rowLatticeVal_vcat_swap (p A B M1 M2 N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le N (M1 + M2))
    (hrank : Γ ⊢[PRAAx] hasFullColRank p (vcatMat A B M1 M2 N) (M1 + M2) N) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat B A M2 M1 N) (M2 + M1) N ⋏
      ZT.eq (rowLatticeVal p (vcatMat A B M1 M2 N) (M1 + M2) N)
        (rowLatticeVal p (vcatMat B A M2 M1 N) (M2 + M1) N) := by
  have hN2 : Γ ⊢[PRAAx] le N (M2 + M1) := le_congr (.eqRefl N) (ipra_add_comm M1 M2) hN1
  have h1 := rowLatticeVal_vcat_swap_half p A B M1 M2 N hp hN1 hN2 hrank
  have h2 := rowLatticeVal_vcat_swap_half p B A M2 M1 N hp hN2 hN1 h1.andE₁
  exact .andI h1.andE₁ (zle_antisymm h2.andE₂ h1.andE₂)

theorem rowLatticeVal_vcat_id_top (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat (identityMat N) A N M N) (N + M) N ⋏
      ZT.eq (rowLatticeVal p (vcatMat (identityMat N) A N M N) (N + M) N)
        (-(ZT.ofNat (clearCost p A M N))) := by
  let V := vcatMat (identityMat N) A N M N
  have hNM : Γ ⊢[PRAAx] le N (N + M) := ipra_le_add_right N M
  have hdetI : Γ ⊢[PRAAx] rationalEq
      (determinant (matMul (rowEmbedTop N M) V N (N + M) N) N) scalarOne :=
    rationalEq_trans
      (determinant_congr_matEq _ (identityMat N) N (matMul_rowEmbedTop_vcat (identityMat N) A N M N))
      (determinant_identityMat N)
  have hrank : Γ ⊢[PRAAx] hasFullColRank p V (N + M) N :=
    fullColRank_of_witness p V (rowEmbedTop N M) (N + M) N hp hNM
      (rowEmbedTop_integral p N M hp)
      (nonzero_of_rationalEq (value_one p hp).andE₁ hdetI)
  let B := rowBasis p V (N + M) N
  let S := rowBasisSpan p V (N + M) N
  let C := rowBasisCoord p V (N + M) N
  have hBdet := rowBasis_det_val p V (N + M) N hp hNM hrank
  have hSpan := rowBasis_span_eq p V (N + M) N hp hNM
  have hSInt := rowBasisSpan_integral p V (N + M) N hp hNM
  have hCInt := rowBasisCoord_integral p V (N + M) N hp hNM
  let S1 := subMat S zero zero N N
  let S2 := subMat S N zero M N
  have hS1Int : Γ ⊢[PRAAx] integralRect p S1 N N :=
    integralRect_subMat p S zero zero N N (N + M) N
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) hNM)
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hSInt
  have hS2Int : Γ ⊢[PRAAx] integralRect p S2 M N :=
    integralRect_subMat p S N zero M N (N + M) N
      (le_refl (N + M)) (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hSInt
  have hS1B_eq : Γ ⊢[PRAAx] matEq (matMul S1 B N N N) (identityMat N) N N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_subMat_rows S B zero N (N + M) N N
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) hNM)
    have p2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) hNM)
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N))
      (matEq_symm hSpan)
    have p3 : Γ ⊢[PRAAx] _ := matEq_subMat_vcat_top (identityMat N) A N M N
    exact matEq_trans p1 (matEq_trans p2 p3)
  have hv1 := value_one p hp
  have hc1 := congr_value p (determinant (identityMat N) N) scalarOne hp hv1.andE₁
    (determinant_identityMat N)
  have hSplit := det_val_split_mul hp (matEq_symm hS1B_eq) hc1.andE₁
  have hnzS1 := hSplit.andE₁.andE₁
  have hS1Val : Γ ⊢[PRAAx] ZT.eq (value p (determinant S1 N)) (-(rowLatticeVal p V (N + M) N)) := by
    refine ZT.derive ?_
    have eSp := ZT.toZ_eq hSplit.andE₂
    have eC1 := ZT.toZ_eq hc1.andE₂
    have eV1 := ZT.toZ_eq hv1.andE₂
    have eBd := ZT.toZ_eq hBdet.andE₂
    rw [ZT.toZ_neg]
    rw [ZT.toZ_add] at eSp
    rw [ZT.toZ_ofNat] at eV1
    simp only [LeanProofs.IPRA.Q.mk_zero, map_zero] at eV1
    linear_combination -eSp + eC1 + eV1 - eBd
  have hBS1_eq := matMul_left_inv_right p S1 B N hp hBdet.andE₁ hS1B_eq
  have hAS1_eq : Γ ⊢[PRAAx] matEq (matMul A S1 M N N) S2 M N := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matEq_subMat_vcat_bot (identityMat N) A N M N)
    have q2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_refl (N + M))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hSpan
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_rows S B N M (N + M) N N (le_refl (N + M)))
    have hA_eq : Γ ⊢[PRAAx] matEq A (matMul S2 B M N N) M N := matEq_trans q1 (matEq_trans q2 q3)
    have t1 : Γ ⊢[PRAAx] _ := matMul_congr_left S1 M N N hA_eq
    have t2 : Γ ⊢[PRAAx] _ := matMul_assoc S2 B S1 M N N N
    have t3 : Γ ⊢[PRAAx] _ := matMul_congr_right S2 M N N hBS1_eq
    have t4 : Γ ⊢[PRAAx] _ := matMul_id_right S2 M N
    exact matEq_trans t1 (matEq_trans t2 (matEq_trans t3 t4))
  have hAS1_int : Γ ⊢[PRAAx] integralRect p (matMul A S1 M N N) M N :=
    integralRect_congr_matEq p _ _ M N hp (wellFormedRect_matMul A S1 M N N) hAS1_eq hS2Int
  have hOpt := colClearMat_optimal p A S1 M N hp hS1Int hnzS1 hAS1_int
  have hUpper : Γ ⊢[PRAAx] zle (rowLatticeVal p V (N + M) N) (-(ZT.ofNat (clearCost p A M N))) :=
    zle_congr (ZT.derive (by
      have hs := ZT.toZ_eq hS1Val
      simp only [ZT.toZ_neg] at hs ⊢
      linear_combination -hs)) (zt_eq_refl _) (zle_neg hOpt)
  let U0 := colClearMat p A M N
  have hU0Int := colClearMat_integral p A M N hp
  have hU0Det := colClearMat_det_val p A M N hp
  have hU0Clr := colClearMat_clears p A M N hp
  have hVU0_eq : Γ ⊢[PRAAx] matEq (matMul V U0 (N + M) N N)
      (vcatMat U0 (matMul A U0 M N N) N M N) (N + M) N :=
    matEq_trans (matMul_vcat_left (identityMat N) A U0 N M N N)
      (matEq_vcatMat (matMul_id_left U0 N N) (matEq_refl _ M N))
  have hVU0_int : Γ ⊢[PRAAx] integralRect p (matMul V U0 (N + M) N N) (N + M) N :=
    integralRect_congr_matEq p _ _ (N + M) N hp (wellFormedRect_matMul V U0 (N + M) N N) hVU0_eq
      (integralRect_vcatMat p U0 (matMul A U0 M N N) N M N hU0Int hU0Clr)
  have hBU0_eq : Γ ⊢[PRAAx] matEq (matMul B U0 N N N) (matMul C (matMul V U0 (N + M) N N) N (N + M) N) N N :=
    matMul_assoc C V U0 N (N + M) N N
  have hBU0_int : Γ ⊢[PRAAx] integralRect p (matMul B U0 N N N) N N :=
    integralRect_congr_matEq p _ _ N N hp (wellFormedRect_matMul B U0 N N N) hBU0_eq
      (integralRect_matMul p C (matMul V U0 (N + M) N N) N (N + M) N hp hCInt hVU0_int)
  have hBU0_val := det_val_mul_right hp hBdet.andE₁ hU0Det.andE₁
  have hBU0_nonneg := integral_nonnegative p (matMul B U0 N N N) N hp
    (integralMatrix_of_integralRect hBU0_int)
  have hLower : Γ ⊢[PRAAx] zle (-(ZT.ofNat (clearCost p A M N))) (rowLatticeVal p V (N + M) N) := by
    have hs := zle_add hBU0_nonneg (zle_refl (-(ZT.ofNat (clearCost p A M N))))
    refine zle_congr ?_ ?_ hs
    · refine ZT.derive ?_
      simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]
      ring
    · refine ZT.derive ?_
      have e1 := ZT.toZ_eq hBU0_val.andE₂
      have e2 := ZT.toZ_eq hBdet.andE₂
      have e3 := ZT.toZ_eq hU0Det.andE₂
      simp only [ZT.toZ_add, ZT.toZ_neg] at e1 ⊢
      linear_combination e1 + e2 + e3
  exact .andI hrank (zle_antisymm hUpper hLower)

theorem rowLatticeVal_vcat_id_bot (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat A (identityMat N) M N N) (M + N) N ⋏
      ZT.eq (rowLatticeVal p (vcatMat A (identityMat N) M N N) (M + N) N)
        (-(ZT.ofNat (clearCost p A M N))) := by
  have htop := rowLatticeVal_vcat_id_top p A M N hp
  have hswap := rowLatticeVal_vcat_swap p (identityMat N) A N M N hp (ipra_le_add_right N M) htop.andE₁
  exact .andI hswap.andE₁ (zt_eq_trans (zt_eq_symm hswap.andE₂) htop.andE₂)

theorem auxClearCost_eq_neg_rowLatticeVal (p T Z M N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat (identityMat c) (matMul T Z M N c) c M c) (c + M) c ⋏
      ZT.eq (rowLatticeVal p (vcatMat (identityMat c) (matMul T Z M N c) c M c) (c + M) c)
        (-(ZT.ofNat (auxClearCost p T Z M N c))) := by
  have htop := rowLatticeVal_vcat_id_top p (matMul T Z M N c) M c hp
  have haux := auxClearCost_eq_clearCost_TZ p T Z M N c hp hNM
  refine .andI htop.andE₁ (ZT.derive ?_)
  have et := ZT.toZ_eq htop.andE₂
  have ea := natEq haux
  rw [ZT.toZ_neg, ZT.toZ_ofNat] at et ⊢
  rw [et, ea]

theorem optCarryCost_eq_neg_rowLatticeVal (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) :
    let Tk := vcatMat (scaleMat (ratio p k.neg k.pos) A M u) (identityMat u) M u u
    Γ ⊢[PRAAx] hasFullColRank p Tk (M + u) u ⋏
      ZT.eq (rowLatticeVal p Tk (M + u) u) (-(ZT.ofNat (optCarryCost p A M u k))) :=
  rowLatticeVal_vcat_id_bot p (scaleMat (ratio p k.neg k.pos) A M u) M u hp

/-! ## Section 2: Optimal Carry Upper Bound and Stabilization -/

/-- Net optimal carry gain `u * k - optCarryCost p A M u k`. -/
def optCarryGain (p A M u : PTm n) (k : ZT n) : ZT n :=
  ZT.ofNat u * k - ZT.ofNat (optCarryCost p A M u k)

@[simp] theorem subst_optCarryGain {l : ℕ} (σ : Fin n → PTm l) (p A M u : PTm n) (k : ZT n) :
    (optCarryGain p A M u k).subst σ =
      optCarryGain (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ M) (Syn.subst σ u)
        (ZT.subst σ k) := by
  simp only [optCarryGain, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat, subst_optCarryCost]

theorem optCarryGain_le_rowLatticeVal (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (huM : Γ ⊢[PRAAx] le u M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p A M u) :
    Γ ⊢[PRAAx] zle (optCarryGain p A M u k) (rowLatticeVal p A M u) := by
  let U := optCarryMat p A M u k
  let s := ratio p k.neg k.pos
  let C := rowBasisCoord p A M u
  let B := rowBasis p A M u
  have hCInt := rowBasisCoord_integral p A M u hp huM
  have hBdet := rowBasis_det_val p A M u hp huM hrank
  have hUInt := optCarryMat_integral p A M u k hp
  have hUdet := optCarryMat_det_val p A M u k hp
  have hUClears := optCarryMat_clears p A M u k hp
  have hProdInt : Γ ⊢[PRAAx] integralRect p
      (matMul C (scaleMat s (matMul A U M u u) M u) u M u) u u :=
    integralRect_matMul p C (scaleMat s (matMul A U M u u) M u) u M u hp hCInt hUClears
  have hProdEq : Γ ⊢[PRAAx] matEq (scaleMat s (matMul B U u u u) u u)
      (matMul C (scaleMat s (matMul A U M u u) M u) u M u) u u := by
    have p1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl s) (matMul_assoc C A U u M u u)
    exact matEq_trans p1 (matEq_symm (scaleMat_mul_left s C (matMul A U M u u) u M u))
  have hSBUint : Γ ⊢[PRAAx] integralRect p (scaleMat s (matMul B U u u u) u u) u u :=
    integralRect_congr_matEq p _ _ u u hp (wellFormedRect_scaleMat s (matMul B U u u u) u u)
      hProdEq hProdInt
  have hBUval := det_val_mul_right hp hBdet.andE₁ hUdet.andE₁
  have hSBUval := determinant_scaleMat_ratio_val p (matMul B U u u u) u k.neg k.pos hp hBUval.andE₁
  have hNonneg := integral_nonnegative p (scaleMat s (matMul B U u u u) u u) u hp
    (integralMatrix_of_integralRect hSBUint)
  have hBound := zle_add hNonneg (zle_refl (optCarryGain p A M u k))
  refine zle_congr ?_ ?_ hBound
  · refine ZT.derive ?_
    simp only [optCarryGain, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
      LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  · refine ZT.derive ?_
    have es := ZT.toZ_eq hSBUval.andE₂
    have ebu := ZT.toZ_eq hBUval.andE₂
    have eb := ZT.toZ_eq hBdet.andE₂
    have eu := ZT.toZ_eq hUdet.andE₂
    dsimp only [optCarryGain]
    rw [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul]
    rw [es, ZT.toZ_add, ZT.toZ_mul, ebu, ZT.toZ_add, eb, eu]
    simp only [ZT.toZ]
    ring

theorem optCarryGain_eq_rowLatticeVal_of_scaled_inv_integral (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (huM : Γ ⊢[PRAAx] le u M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p A M u)
    (hInt : Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p k.pos k.neg) (ratSmithInv p (rowBasis p A M u) u) u u) u u) :
    Γ ⊢[PRAAx] ZT.eq (optCarryGain p A M u k) (rowLatticeVal p A M u) := by
  let B := rowBasis p A M u
  let S := rowBasisSpan p A M u
  let Binv := ratSmithInv p B u
  let t := ratio p k.pos k.neg
  let s := ratio p k.neg k.pos
  let U := scaleMat t Binv u u
  have hBdet := rowBasis_det_val p A M u hp huM hrank
  have hBinvDet := ratSmithInv_det_val p B u hp hBdet.andE₁
  have hUdet := determinant_scaleMat_ratio_val p Binv u k.pos k.neg hp hBinvDet.andE₁
  have hBBinv := ratSmithInv_mul_right p B u hp hBdet.andE₁
  have hSpan := rowBasis_span_eq p A M u hp huM
  have hSInt := rowBasisSpan_integral p A M u hp huM
  have hClearEq : Γ ⊢[PRAAx] matEq (scaleMat s (matMul A U M u u) M u)
      (scaleMat (multiply s t) S M u) M u := by
    have p1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl s) (scaleMat_mul_left t A Binv M u u)
    have p2 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat s t (matMul A Binv M u u) M u
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left Binv M u u hSpan
    have q2 : Γ ⊢[PRAAx] _ := matMul_assoc S B Binv M u u u
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_right S M u u hBBinv
    have q4 : Γ ⊢[PRAAx] _ := matMul_id_right S M u
    have hABinv_eq : Γ ⊢[PRAAx] matEq (matMul A Binv M u u) S M u :=
      matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
    exact matEq_trans (matEq_trans p1 p2)
      (scaleMat_congr_matEq (rationalEq_refl (multiply s t)) hABinv_eq)
  have hClearInt : Γ ⊢[PRAAx] integralRect p (scaleMat s (matMul A U M u u) M u) M u :=
    integralRect_congr_matEq p _ _ M u hp (wellFormedRect_scaleMat s (matMul A U M u u) M u)
      hClearEq (integralRect_scaleMat p (multiply s t) S M u hp (integral_ratio_mul_inv p k hp) hSInt)
  have hOpt := optCarryCost_optimal p A U M u k hp hInt hUdet.andE₁ hClearInt
  have hLower : Γ ⊢[PRAAx] zle (rowLatticeVal p A M u) (optCarryGain p A M u k) := by
    refine zle_congr ?_ ?_ (zle_add (zle_neg hOpt) (zle_refl (ZT.ofNat u * k)))
    · refine ZT.derive ?_
      have eu := ZT.toZ_eq hUdet.andE₂
      have ebi := ZT.toZ_eq hBinvDet.andE₂
      have eb := ZT.toZ_eq hBdet.andE₂
      rw [ZT.toZ_add, ZT.toZ_neg, eu, ZT.toZ_add, ebi, ZT.toZ_neg, eb]
      simp only [ZT.toZ_mul]
      simp only [ZT.toZ]
      ring
    · refine ZT.derive ?_
      dsimp only [optCarryGain]
      rw [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub, ZT.toZ_mul]
      ring
  exact zle_antisymm (optCarryGain_le_rowLatticeVal p A M u k hp huM hrank) hLower

theorem scaled_rowBasis_inv_integral_of_ge_diag (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (huM : Γ ⊢[PRAAx] le u M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p A M u)
    (hge : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      zle (value (Syn.shift p) (cell (Syn.shift (ratSmithS p A M u)) (var 0) (var 0)))
        ⟨Syn.shift k.pos, Syn.shift k.neg⟩)) :
    Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p k.pos k.neg) (ratSmithInv p (rowBasis p A M u) u) u u) u u := by
  let B := rowBasis p A M u
  let S := ratSmithS p A M u
  let Stop := subMat S zero zero u u
  let R := ratSmithR p A M u
  let Rinv := ratSmithRinv p A M u
  let Binv := ratSmithInv p B u
  let t := ratio p k.pos k.neg
  have hBdet := rowBasis_det_val p A M u hp huM hrank
  have hDiag : Γ ⊢[PRAAx] isDiagMat Stop u := isDiagMat_subMat_ratSmithS p A M u hp huM
  have hStopNz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      nonzero (cell (Syn.shift Stop) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let u₁ := Syn.shift u
    let p₁ := Syn.shift p
    let S₁ := ratSmithS p₁ A₁ M₁ u₁
    let Δ := lt (var 0) u₁ :: Γ.map Fm.shift
    have hrank₁ : Δ ⊢[PRAAx] hasFullColRank p₁ A₁ M₁ u₁ := by
      simpa only [Δ, p₁, A₁, M₁, u₁, Fm.shift, subst_hasFullColRank, Syn.shift] using
        hrank.shift.wk
    have hallE : Δ ⊢[PRAAx] lt (var 0) u₁ ⟶ nonzero (cell S₁ (var 0) (var 0)) := by
      simpa only [hasFullColRank, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_ratSmithS] using hrank₁.allE (var 0)
    have hS0 := Prf.impE hallE Prf.hyp0
    have hsub : Δ ⊢[PRAAx] cell (subMat S₁ zero zero u₁ u₁) (var 0) (var 0) ≐
        cell S₁ (var 0) (var 0) :=
      subMat_zero_at S₁ u₁ u₁ (var 0) (var 0) Prf.hyp0 Prf.hyp0
    simpa only [Δ, p₁, A₁, M₁, u₁, S₁, S, Stop, Syn.shift, subst_subMat, subst_ratSmithS,
      ConciseIPRA.PTm.subst_zero] using nonzero_of_rationalEq hS0 (rationalEq_of_eq hsub)
  let Binv' := matMul R (diagInvMat Stop u) u u u
  have hBBinv'_eq : Γ ⊢[PRAAx] matEq (matMul B Binv' u u u) (identityMat u) u u := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left Binv' u u u (rowBasis_eq_topSmith_Rinv p A M u hp huM)
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc Stop Rinv Binv' u u u u
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right Stop u u u
      (matEq_symm (matMul_assoc Rinv R (diagInvMat Stop u) u u u u))
    have hRinvR := (rat_local_smith_unimodular_right p A M u hp).andE₂.andE₂.andE₂
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_right Stop u u u
      (matEq_trans (matMul_congr_left (diagInvMat Stop u) u u u hRinvR)
        (matMul_id_left (diagInvMat Stop u) u u))
    have p5 : Γ ⊢[PRAAx] _ := matMul_diag_diagInv_right Stop u hDiag hStopNz
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))
  have hBinv_eq : Γ ⊢[PRAAx] matEq Binv Binv' u u := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right Binv u u)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right Binv u u u (matEq_symm hBBinv'_eq)
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Binv B Binv' u u u u)
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_left Binv' u u u (ratSmithInv_mul_left p B u hp hBdet.andE₁)
    have q5 : Γ ⊢[PRAAx] _ := matMul_id_left Binv' u u
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 q5)))
  have hScaleDiagInt : Γ ⊢[PRAAx] integralRect p (scaleMat t (diagInvMat Stop u) u u) u u := by
    refine integralRect_intro p (scaleMat t (diagInvMat Stop u) u u) u u ?_
    let p₂ := Syn.shift (Syn.shift p)
    let A₂ := Syn.shift (Syn.shift A)
    let M₂ := Syn.shift (Syn.shift M)
    let u₂ := Syn.shift (Syn.shift u)
    let S₂ := ratSmithS p₂ A₂ M₂ u₂
    let Stop₂ := subMat S₂ zero zero u₂ u₂
    let k₂ : ZT (n + 2) := ⟨Syn.shift (Syn.shift k.pos), Syn.shift (Syn.shift k.neg)⟩
    let t₂ := ratio p₂ k₂.pos k₂.neg
    let Δ := lt (var 0) u₂ :: lt (var 1) u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hcell : Δ ⊢[PRAAx] cell (scaleMat t₂ (diagInvMat Stop₂ u₂) u₂ u₂) (var 1) (var 0) ≐
        multiply t₂ (cell (diagInvMat Stop₂ u₂) (var 1) (var 0)) :=
      scaleMat_at t₂ (diagInvMat Stop₂ u₂) u₂ u₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hintCell : Δ ⊢[PRAAx] integral p₂ (cell (scaleMat t₂ (diagInvMat Stop₂ u₂) u₂ u₂) (var 1) (var 0)) := by
      refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
      · let Δe := (var 1 ≐ var 0) :: Δ
        have hp' : Δe ⊢[PRAAx] prime p₂ := hp₂.wk
        have hnz : Δe ⊢[PRAAx] nonzero (cell S₂ (var 1) (var 1)) := by
          have hStopSh : Δe ⊢[PRAAx] .all (lt (var 0) (Syn.shift u₂) ⟶
              nonzero (cell (Syn.shift Stop₂) (var 0) (var 0))) := by
            simpa only [Δe, Δ, p₂, A₂, M₂, u₂, S₂, Stop₂, S, Stop, Fm.shift, List.map_cons,
              List.map_map, Function.comp_apply, Fm.subst_all, Fm.subst_imp, subst_lt,
              subst_nonzero, subst_cell, subst_subMat, subst_ratSmithS, Syn.subst_var,
              Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift,
              ConciseIPRA.PTm.subst_zero] using hStopNz.shift.shift.wk.wk.wk
          have hInst : Δe ⊢[PRAAx] lt (var 1) u₂ ⟶ nonzero (cell Stop₂ (var 1) (var 1)) := by
            simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
              Syn.inst_zero, Syn.subst_inst_shift] using hStopSh.allE (var 1)
          have h1 : Δe ⊢[PRAAx] nonzero (cell Stop₂ (var 1) (var 1)) := Prf.impE hInst Prf.hyp1.wk
          have hsub : Δe ⊢[PRAAx] cell Stop₂ (var 1) (var 1) ≐ cell S₂ (var 1) (var 1) :=
            subMat_zero_at S₂ u₂ u₂ (var 1) (var 1) Prf.hyp1.wk Prf.hyp1.wk
          exact nonzero_of_rationalEq h1 (rationalEq_of_eq hsub.eqSymm)
        have hge₂ : Δe ⊢[PRAAx] zle (value p₂ (cell S₂ (var 1) (var 1))) k₂ := by
          have hgeSh : Δe ⊢[PRAAx] .all (lt (var 0) (Syn.shift u₂) ⟶
              zle (value (Syn.shift p₂) (cell (Syn.shift S₂) (var 0) (var 0)))
                ⟨Syn.shift k₂.pos, Syn.shift k₂.neg⟩) := by
            simpa only [Δe, Δ, p₂, A₂, M₂, u₂, S₂, k₂, Fm.shift, List.map_cons, List.map_map,
              Function.comp_apply, Fm.subst_all, Fm.subst_imp, subst_lt, subst_zle,
              subst_value, subst_cell, subst_ratSmithS, subst_zt_mk, Syn.subst_var,
              Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
              hge.shift.shift.wk.wk.wk
          have hInst : Δe ⊢[PRAAx] lt (var 1) u₂ ⟶
              zle (value p₂ (cell S₂ (var 1) (var 1))) k₂ := by
            simpa only [Fm.subst_imp, subst_lt, subst_zle, subst_value, subst_cell,
              subst_zt_mk, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hgeSh.allE (var 1)
          exact Prf.impE hInst Prf.hyp1.wk
        have hintDiv := integral_scale_pos_of_ge hp' hnz hge₂
        have hdiag : Δe ⊢[PRAAx] cell (diagInvMat Stop₂ u₂) (var 1) (var 0) ≐
            reciprocal (cell S₂ (var 1) (var 1)) :=
          (diagMat_diag u₂ (diagInvVec Stop₂ u₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqTrans
            ((diagInvVec_at Stop₂ u₂ (var 1) Prf.hyp1.wk).eqTrans
              (RationalDivision.reciprocal_congr (subMat_zero_at S₂ u₂ u₂ (var 1) (var 1) Prf.hyp1.wk Prf.hyp1.wk)))
        have hmul : Δe ⊢[PRAAx] cell (scaleMat t₂ (diagInvMat Stop₂ u₂) u₂ u₂) (var 1) (var 0) ≐
            multiply t₂ (reciprocal (cell S₂ (var 1) (var 1))) :=
          hcell.wk.eqTrans (multiply_congr (.eqRefl t₂) hdiag)
        exact integral_congr (.eqRefl p₂) hmul.eqSymm hintDiv
      · let Δn := neg (var 1 ≐ var 0) :: Δ
        have h0 : Δn ⊢[PRAAx] cell (diagInvMat Stop₂ u₂) (var 1) (var 0) ≐ scalarZero :=
          diagMat_off u₂ (diagInvVec Stop₂ u₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
        have hmul : Δn ⊢[PRAAx] cell (scaleMat t₂ (diagInvMat Stop₂ u₂) u₂ u₂) (var 1) (var 0) ≐ scalarZero :=
          hcell.wk.eqTrans ((multiply_congr (.eqRefl t₂) h0).eqTrans (multiply_zero_right t₂))
        exact integral_congr (.eqRefl p₂) hmul.eqSymm (integral_zero p₂ hp₂.wk)
    simpa only [Δ, p₂, A₂, M₂, u₂, S₂, Stop₂, k₂, t₂, S, Stop, t, Syn.shift, subst_scaleMat,
      subst_ratio, subst_diagInvMat, subst_subMat, subst_ratSmithS,
      ConciseIPRA.PTm.subst_zero] using hintCell
  have hRInt := (rat_local_smith_unimodular_right p A M u hp).andE₁
  have hProdEq : Γ ⊢[PRAAx] matEq (scaleMat t Binv u u)
      (matMul R (scaleMat t (diagInvMat Stop u) u u) u u u) u u :=
    matEq_trans (scaleMat_congr_matEq (rationalEq_refl t) hBinv_eq)
      (matEq_symm (scaleMat_mul_left t R (diagInvMat Stop u) u u u))
  exact integralRect_congr_matEq p _ _ u u hp (wellFormedRect_scaleMat t Binv u u) hProdEq
    (integralRect_matMul p R (scaleMat t (diagInvMat Stop u) u u) u u u hp hRInt hScaleDiagInt)

theorem optCarryGain_eq_rowLatticeVal_of_ge_diag (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (huM : Γ ⊢[PRAAx] le u M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p A M u)
    (hge : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      zle (value (Syn.shift p) (cell (Syn.shift (ratSmithS p A M u)) (var 0) (var 0)))
        ⟨Syn.shift k.pos, Syn.shift k.neg⟩)) :
    Γ ⊢[PRAAx] ZT.eq (optCarryGain p A M u k) (rowLatticeVal p A M u) :=
  optCarryGain_eq_rowLatticeVal_of_scaled_inv_integral p A M u k hp huM hrank
    (scaled_rowBasis_inv_integral_of_ge_diag p A M u k hp huM hrank hge)

/-- Sharp stabilization exponent `v_p(cell (ratSmithS p A M u) (pred u) (pred u))`. -/
def stabilizeExp (p A M u : PTm n) : ZT n :=
  value p (cell (ratSmithS p A M u) (PTm.pred u) (PTm.pred u))

@[simp] theorem subst_stabilizeExp {l : ℕ} (σ : Fin n → PTm l) (p A M u : PTm n) :
    (stabilizeExp p A M u).subst σ =
      stabilizeExp (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ M) (Syn.subst σ u) := by
  simp only [stabilizeExp, subst_value, subst_cell, subst_ratSmithS, PTm.subst_pred]

theorem optCarryGain_stabilizes_at_exp (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (huM : Γ ⊢[PRAAx] le u M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p A M u)
    (hk : Γ ⊢[PRAAx] zle (stabilizeExp p A M u) k) :
    Γ ⊢[PRAAx] ZT.eq (optCarryGain p A M u k) (rowLatticeVal p A M u) := by
  refine optCarryGain_eq_rowLatticeVal_of_ge_diag p A M u k hp huM hrank (.allI (.impI ?_))
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let M₁ := Syn.shift M
  let u₁ := Syn.shift u
  let S₁ := ratSmithS p₁ A₁ M₁ u₁
  let k₁ : ZT (n + 1) := ⟨Syn.shift k.pos, Syn.shift k.neg⟩
  let Δ := lt (var 0) u₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have huM₁ : Δ ⊢[PRAAx] le u₁ M₁ := by
    simpa only [Δ, u₁, M₁, Fm.shift, subst_le, Syn.shift] using huM.shift.wk
  have hrank₁ : Δ ⊢[PRAAx] hasFullColRank p₁ A₁ M₁ u₁ := by
    simpa only [Δ, p₁, A₁, M₁, u₁, Fm.shift, subst_hasFullColRank, Syn.shift] using hrank.shift.wk
  have hk₁ : Δ ⊢[PRAAx] zle (stabilizeExp p₁ A₁ M₁ u₁) k₁ := by
    have h0 : Δ ⊢[PRAAx] (zle (stabilizeExp p A M u) k).subst (fun i => var i.succ) := hk.shift.wk
    rw [subst_zle, subst_stabilizeExp] at h0
    exact h0
  refine .orE (zero_or_succ u₁) ?_ ?_
  · exact lt_irrefl zero _ (lt_of_le_of_lt (zero_le (var 0))
      (lt_congr (.eqRefl (var 0)) Prf.hyp0 Prf.hyp1))
  · let Δs := (u₁ ≐ succ (PTm.pred u₁)) :: Δ
    have hpu : Δs ⊢[PRAAx] lt (PTm.pred u₁) u₁ :=
      lt_congr (.eqRefl _) Prf.hyp0.eqSymm (Order.lt_succ_of_le (le_refl (PTm.pred u₁)))
    have hip : Δs ⊢[PRAAx] le (var 0) (PTm.pred u₁) :=
      Order.le_of_lt_succ (lt_congr (.eqRefl (var 0)) Prf.hyp0 Prf.hyp1)
    have hmin : Δs ⊢[PRAAx] RationalLocalSmith.minNat M₁ u₁ ≐ u₁ :=
      condVal_zero (RationalMatrixAlgebra.isLt_of_le huM₁.wk)
    have hiMin : Δs ⊢[PRAAx] lt (var 0) (RationalLocalSmith.minNat M₁ u₁) :=
      lt_congr (.eqRefl _) hmin.eqSymm Prf.hyp1
    have hpMin : Δs ⊢[PRAAx] lt (PTm.pred u₁) (RationalLocalSmith.minNat M₁ u₁) :=
      lt_congr (.eqRefl _) hmin.eqSymm hpu
    have hdiv := RationalLocalInversion.rat_local_smith_diag_div p₁ A₁ M₁ u₁
      (var 0) (PTm.pred u₁) hp₁.wk hiMin hpMin hip
    have hnzLast : Δs ⊢[PRAAx] nonzero (cell S₁ (PTm.pred u₁) (PTm.pred u₁)) := by
      have hallE : Δs ⊢[PRAAx] lt (PTm.pred u₁) u₁ ⟶
          nonzero (cell S₁ (PTm.pred u₁) (PTm.pred u₁)) := by
        simpa only [hasFullColRank, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
          subst_ratSmithS, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
          (hrank₁.wk : Δs ⊢[PRAAx] _).allE (PTm.pred u₁)
      exact Prf.impE hallE hpu
    simpa only [Δ, p₁, A₁, M₁, u₁, S₁, k₁, Syn.shift, subst_ratSmithS] using
      zle_trans (.impE hdiv.andE₁ hnzLast) hk₁.wk

theorem filteredStackGain_le_stabilized (p T Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hrankDY : Γ ⊢[PRAAx] hasFullColRank p
      (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u) :
    Γ ⊢[PRAAx] zle (filteredStackGain p T Y Z M u c k)
      (rowLatticeVal p (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u -
        filteredRowCost p T Z M (u + c) c) := by
  let D := filteredRowBasis p T Z M (u + c) c
  have hle := optCarryGain_le_rowLatticeVal p (matMul D Y (u + c) (u + c) u) (u + c) u k hp
    (ipra_le_add_right u c) hrankDY
  have hs := zle_add hle (zle_refl (-(filteredRowCost p T Z M (u + c) c)))
  refine zle_congr ?_ ?_ hs
  · refine ZT.derive ?_
    dsimp only [filteredStackGain, filteredCarryCost, optCarryGain]
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub]
    ring
  · refine ZT.derive ?_
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub]
    ring

theorem filteredStackGain_eq_stabilized_of_ge_diag (p T Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hrankDY : Γ ⊢[PRAAx] hasFullColRank p
      (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u)
    (hge : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      zle (value (Syn.shift p) (cell (Syn.shift (ratSmithS p
        (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u)) (var 0) (var 0)))
        ⟨Syn.shift k.pos, Syn.shift k.neg⟩)) :
    Γ ⊢[PRAAx] ZT.eq (filteredStackGain p T Y Z M u c k)
      (rowLatticeVal p (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u -
        filteredRowCost p T Z M (u + c) c) := by
  let D := filteredRowBasis p T Z M (u + c) c
  have heq := optCarryGain_eq_rowLatticeVal_of_ge_diag p (matMul D Y (u + c) (u + c) u)
    (u + c) u k hp (ipra_le_add_right u c) hrankDY hge
  refine ZT.derive ?_
  have eo := ZT.toZ_eq heq
  dsimp only [filteredStackGain, filteredCarryCost, optCarryGain] at eo ⊢
  simp only [ZT.toZ_sub] at eo ⊢
  rw [eo]

theorem filteredStackGain_stabilizes_at_exp (p T Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hrankDY : Γ ⊢[PRAAx] hasFullColRank p
      (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u)
    (hk : Γ ⊢[PRAAx] zle (stabilizeExp p
      (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u) k) :
    Γ ⊢[PRAAx] ZT.eq (filteredStackGain p T Y Z M u c k)
      (rowLatticeVal p (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u -
        filteredRowCost p T Z M (u + c) c) := by
  let D := filteredRowBasis p T Z M (u + c) c
  have heq := optCarryGain_stabilizes_at_exp p (matMul D Y (u + c) (u + c) u)
    (u + c) u k hp (ipra_le_add_right u c) hrankDY hk
  refine ZT.derive ?_
  have eo := ZT.toZ_eq heq
  dsimp only [filteredStackGain, filteredCarryCost, optCarryGain] at eo ⊢
  simp only [ZT.toZ_sub] at eo ⊢
  rw [eo]

/-! ## Section 3: Exact Unfiltered and Filtered Defect Identities -/

/-- `c × (u + c)` `p`-integral left kernel map on `rowBasis p T M (u + c)` annihilating `Y`. -/
def rawKernelMat (p T Y M u c : PTm n) : PTm n :=
  let N := u + c
  let R := rowBasis p T M N
  matMul (subMat (ratSmithL p (matMul R Y N N u) N u) u zero c N) R c N N

/-- `c × (u + c)` `p`-integral left kernel map on `filteredRowBasis p T Z M (u + c) c` annihilating `Y`. -/
def filteredKernelMat (p T Y Z M u c : PTm n) : PTm n :=
  let N := u + c
  let D := filteredRowBasis p T Z M N c
  matMul (subMat (ratSmithL p (matMul D Y N N u) N u) u zero c N) D c N N

/-- `c × c` basis of the extended auxiliary lattice `S = ℤ_(p)^c + L(T) · Z`. -/
def auxSpanBasis (p T Z M N c : PTm n) : PTm n :=
  rowBasis p (vcatMat (identityMat c) (matMul T Z M N c) c M c) (c + M) c

ipra_subst rawKernelMat [subst_matMul, subst_subMat, subst_ratSmithL, subst_rowBasis,
  ConciseIPRA.PTm.subst_zero, PTm.subst_add]
ipra_subst filteredKernelMat [subst_matMul, subst_subMat, subst_ratSmithL, subst_filteredRowBasis,
  ConciseIPRA.PTm.subst_zero, PTm.subst_add]
ipra_subst auxSpanBasis [subst_rowBasis, subst_vcatMat, subst_identityMat, subst_matMul,
  PTm.subst_add]

theorem rowLatticeVal_rowBasis_mul_eq (p T Y M N u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (huN : Γ ⊢[PRAAx] le u N)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p (matMul (rowBasis p T M N) Y N N u) N u) :
    Γ ⊢[PRAAx] hasFullColRank p (matMul T Y M N u) M u ⋏
      ZT.eq (rowLatticeVal p (matMul (rowBasis p T M N) Y N N u) N u)
        (rowLatticeVal p (matMul T Y M N u) M u) := by
  let R := rowBasis p T M N
  let C := rowBasisCoord p T M N
  let S := rowBasisSpan p T M N
  have huM : Γ ⊢[PRAAx] le u M := le_trans huN hNM
  have h1 := rowLatticeVal_antitone p (matMul R Y N N u) (matMul T Y M N u) C N M u hp
    huN huM (rowBasisCoord_integral p T M N hp hNM) (matMul_assoc C T Y N M N u) hrank
  have h2 := rowLatticeVal_antitone p (matMul T Y M N u) (matMul R Y N N u) S M N u hp
    huM huN (rowBasisSpan_integral p T M N hp hNM)
    (matEq_trans (matMul_congr_left Y M N u (rowBasis_span_eq p T M N hp hNM))
      (matMul_assoc S R Y M N N u)) h1.andE₁
  exact .andI h1.andE₁ (zle_antisymm h2.andE₂ h1.andE₂)

private theorem square_left_block_defect (p R Y Z u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hR : Γ ⊢[PRAAx] nonzero (determinant R (u + c)))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c))) :
    let N := u + c
    let B := hcatMat Y Z N u c
    let L := ratSmithL p (matMul R Y N N u) N u
    let K := matMul (subMat L u zero c N) R c N N
    Γ ⊢[PRAAx] hasFullColRank p (matMul R Y N N u) N u ⋏
      nonzero (determinant (matMul K Z c N c) c) ⋏
      ZT.eq (value p (determinant B N) - (rowLatticeVal p (matMul R Y N N u) N u - value p (determinant R N)))
        (value p (determinant (matMul K Z c N c) c)) := by
  intro N B L K
  let RY := matMul R Y N N u
  let RZ := matMul R Z N N c
  let M := matMul L (matMul R B N N N) N N N
  have hLunit := rat_local_smith_unimodular_left p RY N u hp
  have hLdet := unimodular_det_unit p L (ratSmithLinv p RY N u) N hp hLunit
  have hRB_eq : Γ ⊢[PRAAx] matEq (matMul R B N N N) (hcatMat RY RZ N u c) N N :=
    matMul_hcat_right R Y Z N N u c
  have hM_hcat : Γ ⊢[PRAAx] matEq M (hcatMat (matMul L RY N N u) (matMul L RZ N N c) N u c) N N :=
    matEq_trans (matMul_congr_right L N N N hRB_eq) (matMul_hcat_right L RY RZ N N u c)
  have hM_tr_zero : Γ ⊢[PRAAx] matEq (subMat M u zero c u) (zeroMat c u) c u := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_subMat (le_refl (u + c))
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c)) hM_hcat
    have q2 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_left_gen (matMul L RY N N u) (matMul L RZ N N c)
      u c N u c (le_refl (u + c))
    have q3 : Γ ⊢[PRAAx] _ := ratSmithL_mul_bot_zero p RY u c hp
    exact matEq_trans q1 (matEq_trans q2 q3)
  have hM_tri := matEq_trans hM_hcat (matEq_trans (matEq_symm hM_hcat)
    (matEq_blockUpperTri_of_subMat_zero M u c hM_tr_zero))
  have hM_tl : Γ ⊢[PRAAx] matEq (subMat M zero zero u u) (rowBasis p RY N u) u u := by
    have t1 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c)) hM_hcat
    have t2 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_left_gen (matMul L RY N N u) (matMul L RZ N N c)
      zero u N u c (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
    have t3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_rows L RY zero u N N u
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c)))
    exact matEq_trans t1 (matEq_trans t2 t3)
  have hM_br : Γ ⊢[PRAAx] matEq (subMat M u u c c) (matMul K Z c N c) c c := by
    have b1 : Γ ⊢[PRAAx] _ := matEq_subMat (le_refl (u + c)) (le_refl (u + c)) hM_hcat
    have b2 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_right_gen (matMul L RY N N u) (matMul L RZ N N c)
      u c N u c (le_refl (u + c))
    have b3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_rows L RZ u c N N c (le_refl (u + c)))
    have b4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (subMat L u zero c N) R Z c N N c)
    exact matEq_trans b1 (matEq_trans b2 (matEq_trans b3 b4))
  have hM_tri_blocks : Γ ⊢[PRAAx] matEq M
      (blockUpperTri (rowBasis p RY N u) (subMat M zero u u c) (matMul K Z c N c) u c) N N :=
    matEq_trans hM_tri (RationalBlockTriangular.matEq_blockUpperTri hM_tl (matEq_refl _ u c) hM_br)
  have hRB_val := det_val_mul_right hp hR hB
  have hM_val := det_val_mul_right hp hLdet.andE₁ hRB_val.andE₁
  have hdetSplitEq : Γ ⊢[PRAAx] rationalEq (determinant M N)
      (multiply (determinant (rowBasis p RY N u) u) (determinant (matMul K Z c N c) c)) :=
    rationalEq_trans (determinant_congr_matEq _ _ N hM_tri_blocks)
      (determinant_blockUpperTri (rowBasis p RY N u) (subMat M zero u u c) (matMul K Z c N c) u c)
  have hnzProd := nonzero_of_rationalEq hM_val.andE₁ (rationalEq_symm hdetSplitEq)
  have hnzParts := (nonzero_multiply_iff (determinant (rowBasis p RY N u) u)
    (determinant (matMul K Z c N c) c)).iffMp hnzProd
  have hrankRY : Γ ⊢[PRAAx] hasFullColRank p RY N u :=
    fullColRank_of_witness p RY (rowBasisCoord p RY N u) N u hp (ipra_le_add_right u c)
      (rowBasisCoord_integral p RY N u hp (ipra_le_add_right u c)) hnzParts.andE₁
  have hRYdet := rowBasis_det_val p RY N u hp (ipra_le_add_right u c) hrankRY
  have hvm := value_multiply p (determinant (rowBasis p RY N u) u) (determinant (matMul K Z c N c) c)
    hp hRYdet.andE₁ hnzParts.andE₂
  have hvc := congr_value p (determinant M N) _ hp hvm.andE₁ hdetSplitEq
  refine .andI hrankRY (.andI hnzParts.andE₂ (ZT.derive ?_))
  have eM := ZT.toZ_eq hM_val.andE₂
  have eL := ZT.toZ_eq hLdet.andE₂
  have eRB := ZT.toZ_eq hRB_val.andE₂
  have eC := ZT.toZ_eq hvc.andE₂
  have eV := ZT.toZ_eq hvm.andE₂
  have eRY := ZT.toZ_eq hRYdet.andE₂
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero] at eM eL eRB eV ⊢
  linear_combination -eM - eL - eRB + eC + eV + eRY

theorem raw_stack_defect_eq (p T Y Z M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c))) :
    let N := u + c
    let B := hcatMat Y Z N u c
    Γ ⊢[PRAAx] hasFullColRank p (matMul T Y M N u) M u ⋏
      nonzero (determinant (matMul (rawKernelMat p T Y M u c) Z c N c) c) ⋏
      nonzero (determinant (auxSpanBasis p T Z M N c) c) ⋏
      ZT.eq (value p (determinant B N) - (rowLatticeVal p (matMul T Y M N u) M u - filteredRowCost p T Z M N c))
        (value p (determinant (matMul (rawKernelMat p T Y M u c) Z c N c) c) -
          value p (determinant (auxSpanBasis p T Z M N c) c)) := by
  intro N B
  let R := rowBasis p T M N
  have hRdet := rowBasis_det_val p T M N hp hNM hrankT
  have hSq := square_left_block_defect p R Y Z u c hp hRdet.andE₁ hB
  have hMulEq := rowLatticeVal_rowBasis_mul_eq p T Y M N u hp hNM (ipra_le_add_right u c) hSq.andE₁
  have hAux := auxClearCost_eq_neg_rowLatticeVal p T Z M N c hp hNM
  have hAuxDet := rowBasis_det_val p (vcatMat (identityMat c) (matMul T Z M N c) c M c)
    (c + M) c hp (ipra_le_add_right c M) hAux.andE₁
  refine .andI hMulEq.andE₁ (.andI hSq.andE₂.andE₁ (.andI hAuxDet.andE₁ (ZT.derive ?_)))
  have eSq := ZT.toZ_eq hSq.andE₂.andE₂
  have eR := ZT.toZ_eq hRdet.andE₂
  have eM := ZT.toZ_eq hMulEq.andE₂
  have eAd := ZT.toZ_eq hAuxDet.andE₂
  have eAu := ZT.toZ_eq hAux.andE₂
  dsimp only [filteredRowCost, rawKernelMat, auxSpanBasis, N, R] at eSq eR eM eAd eAu ⊢
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_neg] at eSq eAu ⊢
  linear_combination eSq - eR + eM + eAd + eAu

theorem filtered_stack_defect_eq (p T Y Z M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c))) :
    let N := u + c
    let B := hcatMat Y Z N u c
    let D := filteredRowBasis p T Z M N c
    Γ ⊢[PRAAx] hasFullColRank p (matMul D Y N N u) N u ⋏
      nonzero (determinant (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c) ⋏
      zle (ZT.ofNat zero) (value p (determinant (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c)) ⋏
      ZT.eq (value p (determinant B N) - (rowLatticeVal p (matMul D Y N N u) N u - filteredRowCost p T Z M N c))
        (value p (determinant (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c)) := by
  intro N B D
  have hDdet := filteredRowBasis_det_val p T Z M N c hp hNM hrankT
  have hSq := square_left_block_defect p D Y Z u c hp hDdet.andE₁ hB
  let L := ratSmithL p (matMul D Y N N u) N u
  have hLsubInt : Γ ⊢[PRAAx] integralRect p (subMat L u zero c N) c N :=
    integralRect_subMat p L u zero c N N N (le_refl (u + c))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N))
      (rat_local_smith_unimodular_left p (matMul D Y N N u) N u hp).andE₁
  have hDZint := filteredRowBasis_clears_aux p T Z M N c hp
  have hKZ_eq : Γ ⊢[PRAAx] matEq (matMul (filteredKernelMat p T Y Z M u c) Z c N c)
      (matMul (subMat L u zero c N) (matMul D Z N N c) c N c) c c :=
    matMul_assoc (subMat L u zero c N) D Z c N N c
  have hKZ_int : Γ ⊢[PRAAx] integralRect p (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c c :=
    integralRect_congr_matEq p _ _ c c hp (wellFormedRect_matMul _ Z c N c) hKZ_eq
      (integralRect_matMul p (subMat L u zero c N) (matMul D Z N N c) c N c hp hLsubInt hDZint)
  have hKZ_nonneg := integral_nonnegative p (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c hp
    (integralMatrix_of_integralRect hKZ_int)
  refine .andI hSq.andE₁ (.andI hSq.andE₂.andE₁ (.andI hKZ_nonneg (ZT.derive ?_)))
  have eSq := ZT.toZ_eq hSq.andE₂.andE₂
  have eD := ZT.toZ_eq hDdet.andE₂
  dsimp only [filteredKernelMat, N, D] at eSq eD ⊢
  simp only [ZT.toZ_sub] at eSq ⊢
  linear_combination eSq - eD

theorem filtered_defect_le_raw_defect (p T Y Z M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c))) :
    let N := u + c
    Γ ⊢[PRAAx] zle
      (value p (determinant (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c))
      (value p (determinant (matMul (rawKernelMat p T Y M u c) Z c N c) c) -
        value p (determinant (auxSpanBasis p T Z M N c) c)) := by
  intro N
  let D := filteredRowBasis p T Z M N c
  let Cf := filteredRowBasisCoord p T Z M N c
  have hRaw := raw_stack_defect_eq p T Y Z M u c hp hNM hrankT hB
  have hFilt := filtered_stack_defect_eq p T Y Z M u c hp hNM hrankT hB
  have hAnti := rowLatticeVal_antitone p (matMul D Y N N u) (matMul T Y M N u) Cf N M u hp
    (ipra_le_add_right u c) (le_trans (ipra_le_add_right u c) hNM)
    (filteredRowBasisCoord_integral p T Z M N c hp hNM)
    (matEq_trans (matMul_congr_left Y N N u (filteredRowBasis_eq_coord_T p T Z M N c))
      (matMul_assoc Cf T Y N M N u))
    hFilt.andE₁
  let c0 := value p (determinant (hcatMat Y Z N u c) N) + filteredRowCost p T Z M N c
  refine zle_congr ?_ ?_ (zle_add (zle_refl c0) (zle_neg hAnti.andE₂))
  · refine ZT.derive ?_
    have ef := ZT.toZ_eq hFilt.andE₂.andE₂.andE₂
    simp only [c0, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub] at ef ⊢
    linear_combination ef
  · refine ZT.derive ?_
    have er := ZT.toZ_eq hRaw.andE₂.andE₂.andE₂
    simp only [c0, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub] at er ⊢
    linear_combination er

theorem filtered_defect_antitone (p T1 T2 Y Z E M1 M2 u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le (u + c) M1) (hN2 : Γ ⊢[PRAAx] le (u + c) M2)
    (hE : Γ ⊢[PRAAx] integralRect p E M1 M2)
    (heq : Γ ⊢[PRAAx] matEq T1 (matMul E T2 M1 M2 (u + c)) M1 (u + c))
    (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M1 (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c))) :
    let N := u + c
    Γ ⊢[PRAAx] hasFullColRank p T2 M2 N ⋏
      zle (value p (determinant (matMul (filteredKernelMat p T2 Y Z M2 u c) Z c N c) c))
        (value p (determinant (matMul (filteredKernelMat p T1 Y Z M1 u c) Z c N c) c)) := by
  intro N
  have hMonoT := filteredRowCost_antitone p T1 T2 Z E M1 M2 N c hp hN1 hN2 hE heq hrank1
  have hrank2 := hMonoT.andE₁
  have hFilt1 := filtered_stack_defect_eq p T1 Y Z M1 u c hp hN1 hrank1 hB
  have hFilt2 := filtered_stack_defect_eq p T2 Y Z M2 u c hp hN2 hrank2 hB
  let k1 := stabilizeExp p (matMul (filteredRowBasis p T1 Z M1 N c) Y N N u) N u
  let k2 := stabilizeExp p (matMul (filteredRowBasis p T2 Z M2 N c) Y N N u) N u
  have hGainDiff : Γ ⊢[PRAAx] zle
      (rowLatticeVal p (matMul (filteredRowBasis p T1 Z M1 N c) Y N N u) N u -
        filteredRowCost p T1 Z M1 N c)
      (rowLatticeVal p (matMul (filteredRowBasis p T2 Z M2 N c) Y N N u) N u -
        filteredRowCost p T2 Z M2 N c) := by
    refine .orE (RationalPrimeValuationOrder.zle_total k1 k2) ?_ ?_
    · have hs1 := filteredStackGain_stabilizes_at_exp p T1 Y Z M1 u c k2 hp.wk hFilt1.andE₁.wk Prf.hyp0
      have hs2 := filteredStackGain_stabilizes_at_exp p T2 Y Z M2 u c k2 hp hFilt2.andE₁
        (zle_refl k2)
      have hm := (filteredStackGain_monotone p T1 T2 Y Z E M1 M2 u c k2 hp hN1 hN2 hE heq
        hrank1).andE₂
      exact zle_congr hs1 hs2.wk hm.wk
    · have hs1 := filteredStackGain_stabilizes_at_exp p T1 Y Z M1 u c k1 hp hFilt1.andE₁
        (zle_refl k1)
      have hs2 := filteredStackGain_stabilizes_at_exp p T2 Y Z M2 u c k1 hp.wk hFilt2.andE₁.wk Prf.hyp0
      have hm := (filteredStackGain_monotone p T1 T2 Y Z E M1 M2 u c k1 hp hN1 hN2 hE heq
        hrank1).andE₂
      exact zle_congr hs1.wk hs2 hm.wk
  refine .andI hrank2 (zle_congr ?_ ?_
    (zle_add (zle_refl (value p (determinant (hcatMat Y Z N u c) N))) (zle_neg hGainDiff)))
  · refine ZT.derive ?_
    have e2 := ZT.toZ_eq hFilt2.andE₂.andE₂.andE₂
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub] at e2 ⊢
    linear_combination e2
  · refine ZT.derive ?_
    have e1 := ZT.toZ_eq hFilt1.andE₂.andE₂.andE₂
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub] at e1 ⊢
    linear_combination e1

/-! ## Section 4: Quotient Stack Matrices `J` and `J_k` -/

/-- Extended `(M + c) × (u + c)` quotient stack matrix `J(T) := [[T Y, T Z], [0, I_c]]`. -/
def quotientStackMat (T Y Z M u c : PTm n) : PTm n :=
  vcatMat (hcatMat (matMul T Y M (u + c) u) (matMul T Z M (u + c) c) M u c)
    (hcatMat (zeroMat c u) (identityMat c) c u c) M c (u + c)

/-- Extended `(M + (u + c)) × (u + c)` fixed-gain stack matrix
`J_k(T) := [[p^(-k) · T Y, T Z], I_{u + c}]`. -/
def fixedGainStackMat (p T Y Z M u c : PTm n) (k : ZT n) : PTm n :=
  vcatMat
    (hcatMat (scaleMat (ratio p k.neg k.pos) (matMul T Y M (u + c) u) M u)
      (matMul T Z M (u + c) c) M u c)
    (identityMat (u + c)) M (u + c) (u + c)

ipra_subst quotientStackMat [subst_vcatMat, subst_hcatMat, subst_matMul, subst_zeroMat,
  subst_identityMat, PTm.subst_add]

@[simp] theorem subst_fixedGainStackMat {l : ℕ} (σ : Fin n → PTm l)
    (p T Y Z M u c : PTm n) (k : ZT n) :
    Syn.subst σ (fixedGainStackMat p T Y Z M u c k) =
      fixedGainStackMat (Syn.subst σ p) (Syn.subst σ T) (Syn.subst σ Y) (Syn.subst σ Z)
        (Syn.subst σ M) (Syn.subst σ u) (Syn.subst σ c) (ZT.subst σ k) := by
  simp only [fixedGainStackMat, subst_vcatMat, subst_hcatMat, subst_scaleMat, subst_ratio,
    subst_matMul, subst_identityMat, ZT.subst, PTm.subst_add]

private theorem ipra_add_le_add_right {a b c : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (a + c) (b + c) :=
  le_congr (ipra_add_comm c a) (ipra_add_comm c b) (ipra_add_le_add_left h)

private theorem subMat_subMat (A r0 c0 M N r1 c1 m k : PTm n)
    (hm : Γ ⊢[PRAAx] le (r1 + m) M) (hn : Γ ⊢[PRAAx] le (c1 + k) N) :
    Γ ⊢[PRAAx] matEq (subMat (subMat A r0 c0 M N) r1 c1 m k)
      (subMat A (r0 + r1) (c0 + c1) m k) m k := by
  refine matEq_intro _ _ m k ?_
  let A₂ := Syn.shift (Syn.shift A)
  let r0₂ := Syn.shift (Syn.shift r0)
  let c0₂ := Syn.shift (Syn.shift c0)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let r1₂ := Syn.shift (Syn.shift r1)
  let c1₂ := Syn.shift (Syn.shift c1)
  let m₂ := Syn.shift (Syn.shift m)
  let k₂ := Syn.shift (Syn.shift k)
  let Δ := lt (var 0) k₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r1₂ + m₂) M₂ := by
    simpa only [Δ, r1₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hn₂ : Δ ⊢[PRAAx] le (c1₂ + k₂) N₂ := by
    simpa only [Δ, c1₂, k₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hn.shift.shift.wk.wk
  have h1 : Δ ⊢[PRAAx] cell (subMat (subMat A₂ r0₂ c0₂ M₂ N₂) r1₂ c1₂ m₂ k₂) (var 1) (var 0) ≐
      cell (subMat A₂ r0₂ c0₂ M₂ N₂) (r1₂ + var 1) (c1₂ + var 0) :=
    subMat_at (subMat A₂ r0₂ c0₂ M₂ N₂) r1₂ c1₂ m₂ k₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have h2 : Δ ⊢[PRAAx] cell (subMat A₂ r0₂ c0₂ M₂ N₂) (r1₂ + var 1) (c1₂ + var 0) ≐
      cell A₂ (r0₂ + (r1₂ + var 1)) (c0₂ + (c1₂ + var 0)) :=
    subMat_at A₂ r0₂ c0₂ M₂ N₂ (r1₂ + var 1) (c1₂ + var 0)
      (lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂)
      (lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp0) hn₂)
  have h3 : Δ ⊢[PRAAx] cell A₂ (r0₂ + (r1₂ + var 1)) (c0₂ + (c1₂ + var 0)) ≐
      cell A₂ ((r0₂ + r1₂) + var 1) ((c0₂ + c1₂) + var 0) :=
    cell_congr (.eqRefl A₂) (ipra_add_assoc r0₂ r1₂ (var 1)).eqSymm
      (ipra_add_assoc c0₂ c1₂ (var 0)).eqSymm
  have h4 : Δ ⊢[PRAAx] cell (subMat A₂ (r0₂ + r1₂) (c0₂ + c1₂) m₂ k₂) (var 1) (var 0) ≐
      cell A₂ ((r0₂ + r1₂) + var 1) ((c0₂ + c1₂) + var 0) :=
    subMat_at A₂ (r0₂ + r1₂) (c0₂ + c1₂) m₂ k₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, r0₂, c0₂, M₂, N₂, r1₂, c1₂, m₂, k₂, Syn.shift, subst_subMat,
    PTm.subst_add] using rationalEq_of_eq ((h1.eqTrans h2).eqTrans (h3.eqTrans h4.eqSymm))

private theorem matEq_hcat3_subMat (C P N u c : PTm n) :
    Γ ⊢[PRAAx] matEq C (hcatMat (subMat C zero zero P N)
      (hcatMat (subMat C zero N P u) (subMat C zero (N + u) P c) P u c) P N (u + c))
      P (N + (u + c)) := by
  have h1 : Γ ⊢[PRAAx] _ := matEq_hcat_subMat C P N (u + c)
  have h2 : Γ ⊢[PRAAx] _ := matEq_hcat_subMat (subMat C zero N P (u + c)) P u c
  have hL : Γ ⊢[PRAAx] matEq (subMat (subMat C zero N P (u + c)) zero zero P u)
      (subMat C zero N P u) P u := by
    have s1 : Γ ⊢[PRAAx] _ := subMat_subMat C zero N P (u + c) zero zero P u
      (le_congr (ipra_zero_add P).eqSymm (.eqRefl _) (le_refl P))
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
    exact matEq_trans s1 (matEq_of_eq (subMat_congr (.eqRefl C) (ipra_add_zero zero)
      (ipra_add_zero N) (.eqRefl P) (.eqRefl u)))
  have hR : Γ ⊢[PRAAx] matEq (subMat (subMat C zero N P (u + c)) zero u P c)
      (subMat C zero (N + u) P c) P c := by
    have s1 : Γ ⊢[PRAAx] _ := subMat_subMat C zero N P (u + c) zero u P c
      (le_congr (ipra_zero_add P).eqSymm (.eqRefl _) (le_refl P)) (le_refl (u + c))
    exact matEq_trans s1 (matEq_of_eq (subMat_congr (.eqRefl C) (ipra_add_zero zero)
      (.eqRefl (N + u)) (.eqRefl P) (.eqRefl c)))
  exact matEq_trans h1 (matEq_hcatMat (matEq_refl _ P N) (matEq_trans h2 (matEq_hcatMat hL hR)))

private theorem shiftPermMat_det_val (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant (shiftPermMat a b) (a + b)) ⋏
      ZT.eq (value p (determinant (shiftPermMat a b) (a + b))) (ZT.ofNat zero) := by
  have hunim : Γ ⊢[PRAAx] unimodular p (shiftPermMat a b)
      (RationalBlockMatrices.shiftPermInvMat a b) (a + b) :=
    .andI (integralRect_shiftPermMat p a b hp)
      (.andI (RationalBlockTriangular.integralRect_shiftPermInvMat p a b hp)
        (.andI (shiftPerm_inv a b) (shiftPerm_inv_left a b)))
  exact unimodular_det_unit p (shiftPermMat a b)
    (RationalBlockMatrices.shiftPermInvMat a b) (a + b) hp hunim

private theorem matEq_vcat_hcat_blockLowerTri (A11 A21 A22 p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (vcatMat (hcatMat A11 (zeroMat p q) p p q) (hcatMat A21 A22 q p q) p q (p + q))
      (blockLowerTri A11 A21 A22 p q) (p + q) (p + q) := by
  refine matEq_intro _ _ (p + q) (p + q) ?_
  let A11₂ := Syn.shift (Syn.shift A11)
  let A21₂ := Syn.shift (Syn.shift A21)
  let A22₂ := Syn.shift (Syn.shift A22)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let V := vcatMat (hcatMat A11₂ (zeroMat p₂ q₂) p₂ p₂ q₂)
    (hcatMat A21₂ A22₂ q₂ p₂ q₂) p₂ q₂ (p₂ + q₂)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have eq : Δ ⊢[PRAAx] cell V (var 1) (var 0) ≐
      cell (blockLowerTri A11₂ A21₂ A22₂ p₂ q₂) (var 1) (var 0) := by
    refine .orE (lt_or_le (var 1) p₂) ?_ ?_
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δtl := lt (var 0) p₂ :: lt (var 1) p₂ :: Δ
        have hV1 : Δtl ⊢[PRAAx] cell V (var 1) (var 0) ≐
            cell (hcatMat A11₂ (zeroMat p₂ q₂) p₂ p₂ q₂) (var 1) (var 0) :=
          vcatMat_top _ _ p₂ q₂ (p₂ + q₂) (var 1) (var 0) Prf.hyp0.wk Prf.hyp0.wk.wk
        have hV2 : Δtl ⊢[PRAAx] cell (hcatMat A11₂ (zeroMat p₂ q₂) p₂ p₂ q₂) (var 1) (var 0) ≐
            cell A11₂ (var 1) (var 0) :=
          hcatMat_left A11₂ (zeroMat p₂ q₂) p₂ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0
        have hB : Δtl ⊢[PRAAx] cell (blockLowerTri A11₂ A21₂ A22₂ p₂ q₂) (var 1) (var 0) ≐
            cell A11₂ (var 1) (var 0) :=
          blockLowerTri_tl A11₂ A21₂ A22₂ p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0
        exact (hV1.eqTrans hV2).eqTrans hB.eqSymm
      · let Δtr := le p₂ (var 0) :: lt (var 1) p₂ :: Δ
        have hjq : Δtr ⊢[PRAAx] lt (PTm.monus (var 0) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        have hV1 : Δtr ⊢[PRAAx] cell V (var 1) (var 0) ≐
            cell (hcatMat A11₂ (zeroMat p₂ q₂) p₂ p₂ q₂) (var 1) (var 0) :=
          vcatMat_top _ _ p₂ q₂ (p₂ + q₂) (var 1) (var 0) Prf.hyp0.wk Prf.hyp0.wk.wk
        have hV2 : Δtr ⊢[PRAAx] cell (hcatMat A11₂ (zeroMat p₂ q₂) p₂ p₂ q₂) (var 1) (var 0) ≐
            cell (zeroMat p₂ q₂) (var 1) (PTm.monus (var 0) p₂) :=
          hcatMat_right A11₂ (zeroMat p₂ q₂) p₂ p₂ q₂ (var 1) (var 0)
            Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk
        have hV3 : Δtr ⊢[PRAAx] cell (zeroMat p₂ q₂) (var 1) (PTm.monus (var 0) p₂) ≐ scalarZero :=
          zeroMat_at p₂ q₂ (var 1) (PTm.monus (var 0) p₂) Prf.hyp0.wk hjq
        have hB : Δtr ⊢[PRAAx] cell (blockLowerTri A11₂ A21₂ A22₂ p₂ q₂) (var 1) (var 0) ≐ scalarZero :=
          blockLowerTri_tr A11₂ A21₂ A22₂ p₂ q₂ (var 1) (var 0)
            Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact ((hV1.eqTrans hV2).eqTrans hV3).eqTrans hB.eqSymm
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δbl := lt (var 0) p₂ :: le p₂ (var 1) :: Δ
        have hiq : Δbl ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        have hV1 : Δbl ⊢[PRAAx] cell V (var 1) (var 0) ≐
            cell (hcatMat A21₂ A22₂ q₂ p₂ q₂) (PTm.monus (var 1) p₂) (var 0) :=
          vcatMat_bot _ _ p₂ q₂ (p₂ + q₂) (var 1) (var 0)
            Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0.wk.wk
        have hV2 : Δbl ⊢[PRAAx] cell (hcatMat A21₂ A22₂ q₂ p₂ q₂) (PTm.monus (var 1) p₂) (var 0) ≐
            cell A21₂ (PTm.monus (var 1) p₂) (var 0) :=
          hcatMat_left A21₂ A22₂ q₂ p₂ q₂ (PTm.monus (var 1) p₂) (var 0) hiq Prf.hyp0
        have hB : Δbl ⊢[PRAAx] cell (blockLowerTri A11₂ A21₂ A22₂ p₂ q₂) (var 1) (var 0) ≐
            cell A21₂ (PTm.monus (var 1) p₂) (var 0) :=
          blockLowerTri_bl A11₂ A21₂ A22₂ p₂ q₂ (var 1) (var 0)
            Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0
        exact (hV1.eqTrans hV2).eqTrans hB.eqSymm
      · let Δbr := le p₂ (var 0) :: le p₂ (var 1) :: Δ
        have hiq : Δbr ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        have hV1 : Δbr ⊢[PRAAx] cell V (var 1) (var 0) ≐
            cell (hcatMat A21₂ A22₂ q₂ p₂ q₂) (PTm.monus (var 1) p₂) (var 0) :=
          vcatMat_bot _ _ p₂ q₂ (p₂ + q₂) (var 1) (var 0)
            Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0.wk.wk
        have hV2 : Δbr ⊢[PRAAx] cell (hcatMat A21₂ A22₂ q₂ p₂ q₂) (PTm.monus (var 1) p₂) (var 0) ≐
            cell A22₂ (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) :=
          hcatMat_right A21₂ A22₂ q₂ p₂ q₂ (PTm.monus (var 1) p₂) (var 0)
            hiq Prf.hyp0 Prf.hyp0.wk.wk
        have hB : Δbr ⊢[PRAAx] cell (blockLowerTri A11₂ A21₂ A22₂ p₂ q₂) (var 1) (var 0) ≐
            cell A22₂ (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) :=
          blockLowerTri_br A11₂ A21₂ A22₂ p₂ q₂ (var 1) (var 0)
            Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact (hV1.eqTrans hV2).eqTrans hB.eqSymm
  simpa only [Δ, V, A11₂, A21₂, A22₂, p₂, q₂, Syn.shift, subst_vcatMat, subst_hcatMat,
    subst_zeroMat, subst_blockLowerTri, PTm.subst_add] using rationalEq_of_eq eq

private theorem matMul_hcat_vcat_id_bot (A B M N u : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A B u N u) (vcatMat M (identityMat u) N u u) u (N + u) u)
      (matAdd (matMul A M u N u) B u u) u u :=
  matEq_trans (matMul_hcat_vcat A B M (identityMat u) u N u u)
    (RationalBlockTriangular.matAdd_congr_matEq (matEq_refl _ u u) (matMul_id_right B u u))

private theorem matMul_quotientStackMat (E X Y Z P Q u c : PTm n) :
    let N := u + c
    let ME := vcatMat (hcatMat E (zeroMat P c) P Q c)
      (hcatMat (zeroMat c Q) (identityMat c) c Q c) P c (Q + c)
    Γ ⊢[PRAAx] matEq (matMul ME (quotientStackMat X Y Z Q u c) (P + c) (Q + c) N)
      (quotientStackMat (matMul E X P Q N) Y Z P u c) (P + c) N := by
  intro N ME
  have hTop : Γ ⊢[PRAAx] matEq
      (matMul (hcatMat E (zeroMat P c) P Q c) (quotientStackMat X Y Z Q u c) P (Q + c) N)
      (hcatMat (matMul (matMul E X P Q N) Y P N u) (matMul (matMul E X P Q N) Z P N c) P u c)
      P N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat E (zeroMat P c)
      (hcatMat (matMul X Y Q N u) (matMul X Z Q N c) Q u c)
      (hcatMat (zeroMat c u) (identityMat c) c u c) P Q c N
    have p2 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
      (matEq_trans (matMul_hcat_right E (matMul X Y Q N u) (matMul X Z Q N c) P Q u c)
        (matEq_hcatMat (matEq_symm (matMul_assoc E X Y P Q N u))
          (matEq_symm (matMul_assoc E X Z P Q N c))))
      (matMul_zero_left P c N (hcatMat (zeroMat c u) (identityMat c) c u c))
    exact matEq_trans p1 (matEq_trans p2 (matAdd_zero_right _ P N))
  have hBot : Γ ⊢[PRAAx] matEq
      (matMul (hcatMat (zeroMat c Q) (identityMat c) c Q c) (quotientStackMat X Y Z Q u c) c (Q + c) N)
      (hcatMat (zeroMat c u) (identityMat c) c u c) c N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (zeroMat c Q) (identityMat c)
      (hcatMat (matMul X Y Q N u) (matMul X Z Q N c) Q u c)
      (hcatMat (zeroMat c u) (identityMat c) c u c) c Q c N
    have q2 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
      (matMul_zero_left c Q N (hcatMat (matMul X Y Q N u) (matMul X Z Q N c) Q u c))
      (matMul_id_left (hcatMat (zeroMat c u) (identityMat c) c u c) c N)
    exact matEq_trans q1 (matEq_trans q2 (matAdd_zero_left _ c N))
  exact matEq_trans (matMul_vcat_left (hcatMat E (zeroMat P c) P Q c)
    (hcatMat (zeroMat c Q) (identityMat c) c Q c) (quotientStackMat X Y Z Q u c) P c (Q + c) N)
    (matEq_vcatMat hTop hBot)

private theorem matMul_fixedGainStackMat (p E X Y Z P Q u c : PTm n) (k : ZT n) :
    let N := u + c
    let ME := vcatMat (hcatMat E (zeroMat P N) P Q N)
      (hcatMat (zeroMat N Q) (identityMat N) N Q N) P N (Q + N)
    Γ ⊢[PRAAx] matEq (matMul ME (fixedGainStackMat p X Y Z Q u c k) (P + N) (Q + N) N)
      (fixedGainStackMat p (matMul E X P Q N) Y Z P u c k) (P + N) N := by
  intro N ME
  let s := ratio p k.neg k.pos
  have hTop : Γ ⊢[PRAAx] matEq
      (matMul (hcatMat E (zeroMat P N) P Q N) (fixedGainStackMat p X Y Z Q u c k) P (Q + N) N)
      (hcatMat (scaleMat s (matMul (matMul E X P Q N) Y P N u) P u)
        (matMul (matMul E X P Q N) Z P N c) P u c) P N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat E (zeroMat P N)
      (hcatMat (scaleMat s (matMul X Y Q N u) Q u) (matMul X Z Q N c) Q u c)
      (identityMat N) P Q N N
    have hLscale : Γ ⊢[PRAAx] matEq (matMul E (scaleMat s (matMul X Y Q N u) Q u) P Q u)
        (scaleMat s (matMul (matMul E X P Q N) Y P N u) P u) P u :=
      matEq_trans (scaleMat_mul_left s E (matMul X Y Q N u) P Q u)
        (scaleMat_congr_matEq (rationalEq_refl s) (matEq_symm (matMul_assoc E X Y P Q N u)))
    have p2 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
      (matEq_trans (matMul_hcat_right E (scaleMat s (matMul X Y Q N u) Q u)
          (matMul X Z Q N c) P Q u c)
        (matEq_hcatMat hLscale (matEq_symm (matMul_assoc E X Z P Q N c))))
      (matMul_zero_left P N N (identityMat N))
    exact matEq_trans p1 (matEq_trans p2 (matAdd_zero_right _ P N))
  have hBot : Γ ⊢[PRAAx] matEq
      (matMul (hcatMat (zeroMat N Q) (identityMat N) N Q N)
        (fixedGainStackMat p X Y Z Q u c k) N (Q + N) N)
      (identityMat N) N N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (zeroMat N Q) (identityMat N)
      (hcatMat (scaleMat s (matMul X Y Q N u) Q u) (matMul X Z Q N c) Q u c)
      (identityMat N) N Q N N
    have q2 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
      (matMul_zero_left N Q N (hcatMat (scaleMat s (matMul X Y Q N u) Q u) (matMul X Z Q N c) Q u c))
      (matMul_id_left (identityMat N) N N)
    exact matEq_trans q1 (matEq_trans q2 (matAdd_zero_left _ N N))
  exact matEq_trans (matMul_vcat_left (hcatMat E (zeroMat P N) P Q N)
    (hcatMat (zeroMat N Q) (identityMat N) N Q N) (fixedGainStackMat p X Y Z Q u c k) P N (Q + N) N)
    (matEq_vcatMat hTop hBot)

private theorem matEq_shiftPerm_ratSmithL_tr_zero (p BJ u c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let N := u + c
    let BJR := subMat BJ zero u N c
    let LJ := ratSmithL p BJR (c + u) c
    let P := matMul (shiftPermMat c u) LJ (c + u) (c + u) (c + u)
    let MJ := matMul P BJ N N N
    Γ ⊢[PRAAx] matEq (subMat MJ zero u u c) (zeroMat u c) u c := by
  intro N BJR LJ P MJ
  have h0uN : Γ ⊢[PRAAx] le (zero + u) N :=
    le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c)
  have h0uCu : Γ ⊢[PRAAx] le (zero + u) (c + u) :=
    le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_left u c)
  have h0cc : Γ ⊢[PRAAx] le (zero + c) c :=
    le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c)
  have s0a : Γ ⊢[PRAAx] _ := matEq_of_eq (M := u) (N := c) (subMat_congr (.eqRefl MJ)
    (ipra_add_zero zero).eqSymm (ipra_add_zero u).eqSymm (.eqRefl u) (.eqRefl c))
  have s0b : Γ ⊢[PRAAx] _ := matEq_symm (subMat_subMat MJ zero u N c zero zero u c h0uN h0cc)
  have s1 : Γ ⊢[PRAAx] _ := matEq_subMat h0uN h0cc
    (matEq_symm (matMul_subMat_cols P BJ N N u c N (le_refl N)))
  have hDimP : Γ ⊢[PRAAx] matMul P BJR N N c ≐ matMul P BJR (c + u) (c + u) c :=
    matMul_congr (.eqRefl P) (.eqRefl BJR) (ipra_add_comm u c) (ipra_add_comm u c) (.eqRefl c)
  have s3 : Γ ⊢[PRAAx] _ := matEq_subMat h0uCu h0cc
    (matEq_trans (matEq_of_eq hDimP)
      (matMul_assoc (shiftPermMat c u) LJ BJR (c + u) (c + u) (c + u) c))
  have s4 : Γ ⊢[PRAAx] _ := matMul_shiftPerm_swap_top (matMul LJ BJR (c + u) (c + u) c) c u c
  have s5 : Γ ⊢[PRAAx] _ := ratSmithL_mul_bot_zero p BJR c u hp
  exact matEq_trans s0a (matEq_trans s0b (matEq_trans s1 (matEq_trans s3 (matEq_trans s4 s5))))

theorem quotientStackMat_val_eq (p T Y Z M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hrankDY : Γ ⊢[PRAAx] hasFullColRank p
      (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u) :
    let N := u + c
    let J := quotientStackMat T Y Z M u c
    let D := filteredRowBasis p T Z M N c
    Γ ⊢[PRAAx] hasFullColRank p J (M + c) N ⋏
      ZT.eq (rowLatticeVal p J (M + c) N - rowLatticeVal p T M N)
        (rowLatticeVal p (matMul D Y N N u) N u - filteredRowCost p T Z M N c) := by
  intro N J D
  let R := rowBasis p T M N
  let J_R := quotientStackMat R Y Z N u c
  let RY := matMul R Y N N u
  let RZ := matMul R Z N N c
  let DY := matMul D Y N N u
  let DZ := matMul D Z N N c
  let VZ := vcatMat RZ (identityMat c) N c c
  let Wclr := rowClearMat p RZ N c
  have hRdet := rowBasis_det_val p T M N hp hNM hrankT
  have hSpan := rowBasis_span_eq p T M N hp hNM
  have hCInt := rowBasisCoord_integral p T M N hp hNM
  have hSInt := rowBasisSpan_integral p T M N hp hNM
  have hVZ := rowLatticeVal_vcat_id_bot p RZ N c hp
  have hWInt := rowClearMat_integral p RZ N c hp
  have hDYdet := rowBasis_det_val p DY N u hp (ipra_le_add_right u c) hrankDY
  have hVZdet := rowBasis_det_val p VZ (N + c) c hp (ipra_le_add_left c N) hVZ.andE₁
  -- Step 2: upper bound on J_R via C_up
  let KY := rowBasisCoord p DY N u
  let C1 := matMul KY Wclr u N N
  let C2 := matNeg (matMul KY DZ u N c) u c
  let Ctop := hcatMat C1 C2 u N c
  let Cbot := rowBasisCoord p VZ (N + c) c
  let Cup := vcatMat Ctop Cbot u c (N + c)
  have hKYInt := rowBasisCoord_integral p DY N u hp (ipra_le_add_right u c)
  have hDZInt := filteredRowBasis_clears_aux p T Z M N c hp
  have hC1Int : Γ ⊢[PRAAx] integralRect p C1 u N := integralRect_matMul p KY Wclr u N N hp hKYInt hWInt
  have hC2Int : Γ ⊢[PRAAx] integralRect p C2 u c :=
    integralRect_matNeg p (matMul KY DZ u N c) u c hp
      (integralRect_matMul p KY DZ u N c hp hKYInt hDZInt)
  have hCbotInt := rowBasisCoord_integral p VZ (N + c) c hp (ipra_le_add_left c N)
  have hCupInt : Γ ⊢[PRAAx] integralRect p Cup N (N + c) :=
    integralRect_vcatMat p Ctop Cbot u c (N + c)
      (integralRect_hcatMat p C1 C2 u N c hC1Int hC2Int) hCbotInt
  have hC1RY : Γ ⊢[PRAAx] matEq (matMul C1 RY u N u) (rowBasis p DY N u) u u :=
    matEq_trans (matMul_assoc KY Wclr RY u N N u)
      (matMul_congr_right KY u N u (matEq_symm (matMul_assoc Wclr R Y N N N u)))
  have hC1RZ : Γ ⊢[PRAAx] matEq (matMul C1 RZ u N c) (matMul KY DZ u N c) u c :=
    matEq_trans (matMul_assoc KY Wclr RZ u N N c)
      (matMul_congr_right KY u N c (matEq_symm (matMul_assoc Wclr R Z N N N c)))
  have hCtop_JR : Γ ⊢[PRAAx] matEq (matMul Ctop J_R u (N + c) N)
      (hcatMat (rowBasis p DY N u) (zeroMat u c) u u c) u N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat C1 C2 (hcatMat RY RZ N u c)
      (hcatMat (zeroMat c u) (identityMat c) c u c) u N c N
    have p2 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
      (matEq_trans (matMul_hcat_right C1 RY RZ u N u c)
        (matEq_hcatMat hC1RY hC1RZ))
      (matEq_trans (matMul_hcat_right C2 (zeroMat c u) (identityMat c) u c u c)
        (matEq_hcatMat (matMul_zero_right u c u C2) (matMul_id_right C2 u c)))
    have p3 : Γ ⊢[PRAAx] _ := matAdd_hcatMat (rowBasis p DY N u) (matMul KY DZ u N c)
      (zeroMat u u) C2 u u c
    have p4 : Γ ⊢[PRAAx] _ := matEq_hcatMat (matAdd_zero_right (rowBasis p DY N u) u u)
      (matAdd_neg_cancel (matMul KY DZ u N c) u c)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))
  let Cb1 := subMat Cbot zero zero c N
  let Cb2 := subMat Cbot zero N c c
  let Abl := matMul Cb1 RY c N u
  have hCbot_split : Γ ⊢[PRAAx] matEq Cbot (hcatMat Cb1 Cb2 c N c) c (N + c) :=
    matEq_hcat_subMat Cbot c N c
  have hCbot_JR : Γ ⊢[PRAAx] matEq (matMul Cbot J_R c (N + c) N)
      (hcatMat Abl (rowBasis p VZ (N + c) c) c u c) c N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left J_R c (N + c) N hCbot_split
    have q2 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat Cb1 Cb2 (hcatMat RY RZ N u c)
      (hcatMat (zeroMat c u) (identityMat c) c u c) c N c N
    have q3 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
      (matMul_hcat_right Cb1 RY RZ c N u c)
      (matEq_trans (matMul_hcat_right Cb2 (zeroMat c u) (identityMat c) c c u c)
        (matEq_hcatMat (matMul_zero_right c c u Cb2) (matMul_id_right Cb2 c c)))
    have q4 : Γ ⊢[PRAAx] _ := matAdd_hcatMat Abl (matMul Cb1 RZ c N c) (zeroMat c u) Cb2 c u c
    have hRblock : Γ ⊢[PRAAx] matEq (matAdd (matMul Cb1 RZ c N c) Cb2 c c)
        (rowBasis p VZ (N + c) c) c c := by
      have r1 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
        (matEq_refl (matMul Cb1 RZ c N c) c c) (matEq_symm (matMul_id_right Cb2 c c))
      have r2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_hcat_vcat Cb1 Cb2 RZ (identityMat c) c N c c)
      have r3 : Γ ⊢[PRAAx] _ := matMul_congr_left VZ c (N + c) c (matEq_symm hCbot_split)
      exact matEq_trans r1 (matEq_trans r2 r3)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4
      (matEq_hcatMat (matAdd_zero_right Abl c u) hRblock))))
  have hCup_tri : Γ ⊢[PRAAx] matEq (matMul Cup J_R N (N + c) N)
      (blockLowerTri (rowBasis p DY N u) Abl (rowBasis p VZ (N + c) c) u c) N N :=
    matEq_trans (matMul_vcat_left Ctop Cbot J_R u c (N + c) N)
      (matEq_trans (matEq_vcatMat hCtop_JR hCbot_JR)
        (matEq_vcat_hcat_blockLowerTri (rowBasis p DY N u) Abl (rowBasis p VZ (N + c) c) u c))
  have hCup_detEq := rationalEq_trans (determinant_congr_matEq _ _ N hCup_tri)
    (determinant_blockLowerTri (rowBasis p DY N u) Abl (rowBasis p VZ (N + c) c) u c)
  have hCup_vm := value_multiply p (determinant (rowBasis p DY N u) u)
    (determinant (rowBasis p VZ (N + c) c) c) hp hDYdet.andE₁ hVZdet.andE₁
  have hCup_det := congr_value p (determinant (matMul Cup J_R N (N + c) N) N) _
    hp hCup_vm.andE₁ hCup_detEq
  have hUpperJR := rowLatticeVal_le_of_integral_comb p J_R Cup (N + c) N hp
    (ipra_le_add_right N c) hCupInt hCup_det.andE₁
  have hrankJR := hUpperJR.andE₁
  have hJR_le : Γ ⊢[PRAAx] zle (rowLatticeVal p J_R (N + c) N)
      (rowLatticeVal p DY N u - ZT.ofNat (auxClearCost p T Z M N c)) := by
    refine zle_congr (zt_eq_refl _) ?_ hUpperJR.andE₂
    refine ZT.derive ?_
    have ec := ZT.toZ_eq hCup_det.andE₂
    have ev := ZT.toZ_eq hCup_vm.andE₂
    have ed := ZT.toZ_eq hDYdet.andE₂
    have ez := ZT.toZ_eq hVZdet.andE₂
    have ea := ZT.toZ_eq hVZ.andE₂
    rw [ZT.toZ_add] at ev
    rw [ZT.toZ_sub, ec, ev, ed, ez, ea]
    simp only [ZT.toZ_neg, ZT.toZ_ofNat, auxClearCost]
    ring
  -- Step 3: lower bound on J_R
  let BJ := rowBasis p J_R (N + c) N
  let CJ := rowBasisCoord p J_R (N + c) N
  let BJR := subMat BJ zero u N c
  let LJ := ratSmithL p BJR (c + u) c
  let P := matMul (shiftPermMat c u) LJ (c + u) (c + u) (c + u)
  let MJ := matMul P BJ N N N
  let CM := matMul P CJ N N (N + c)
  have hBJdet := rowBasis_det_val p J_R (N + c) N hp (ipra_le_add_right N c) hrankJR
  have hCJInt := rowBasisCoord_integral p J_R (N + c) N hp (ipra_le_add_right N c)
  have hSpUnit := shiftPermMat_det_val p c u hp
  have hLJunit := unimodular_det_unit p LJ (ratSmithLinv p BJR (c + u) c) (c + u) hp
    (rat_local_smith_unimodular_left p BJR (c + u) c hp)
  have hPInt_cu : Γ ⊢[PRAAx] integralRect p P (c + u) (c + u) :=
    integralRect_matMul p (shiftPermMat c u) LJ (c + u) (c + u) (c + u) hp
      (integralRect_shiftPermMat p c u hp)
      (rat_local_smith_unimodular_left p BJR (c + u) c hp).andE₁
  have hPInt : Γ ⊢[PRAAx] integralRect p P N N :=
    integralRect_congr_dims (ipra_add_comm c u) (ipra_add_comm c u) hPInt_cu
  have hPval_cu := det_val_mul_right hp hSpUnit.andE₁ hLJunit.andE₁
  have hPval := congr_value p (determinant P N) (determinant P (c + u)) hp hPval_cu.andE₁
    (rationalEq_of_eq (determinant_congr (.eqRefl P) (ipra_add_comm u c)))
  have hMJ_val := det_val_mul_right hp hPval.andE₁ hBJdet.andE₁
  have hCMInt : Γ ⊢[PRAAx] integralRect p CM N (N + c) :=
    integralRect_matMul p P CJ N N (N + c) hp hPInt hCJInt
  have hMJ_CM : Γ ⊢[PRAAx] matEq MJ (matMul CM J_R N (N + c) N) N N :=
    matEq_symm (matMul_assoc P CJ J_R N N (N + c) N)
  have hMJ_tr_zero : Γ ⊢[PRAAx] matEq (subMat MJ zero u u c) (zeroMat u c) u c :=
    matEq_shiftPerm_ratSmithL_tr_zero p BJ u c hp
  have hMJ_tri := matEq_blockLowerTri_of_subMat_zero MJ u c hMJ_tr_zero
  let Atl := subMat MJ zero zero u u
  let Abl_m := subMat MJ u zero c u
  let Abr := subMat MJ u u c c
  have hMJ_detEq := rationalEq_trans (determinant_congr_matEq _ _ N hMJ_tri)
    (determinant_blockLowerTri Atl Abl_m Abr u c)
  have hMJ_nz := nonzero_of_rationalEq hMJ_val.andE₁ (rationalEq_symm hMJ_detEq)
  have hPart_nz := (nonzero_multiply_iff (determinant Atl u) (determinant Abr c)).iffMp hMJ_nz
  have hMJ_vm := value_multiply p (determinant Atl u) (determinant Abr c) hp
    hPart_nz.andE₁ hPart_nz.andE₂
  have hMJ_vc := congr_value p (determinant MJ N) _ hp hMJ_vm.andE₁ hMJ_detEq
  -- Split CM rows into CMt (u × (N + c)) and CMb (c × (N + c))
  let CMt := subMat CM zero zero u (N + c)
  let CMb := subMat CM u zero c (N + c)
  let Q1t := subMat CMt zero zero u N
  let Q2t := subMat CMt zero N u c
  have hCMtInt : Γ ⊢[PRAAx] integralRect p CMt u (N + c) :=
    integralRect_subMat p CM zero zero u (N + c) N (N + c)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
      (le_congr (ipra_zero_add (N + c)).eqSymm (.eqRefl _) (le_refl (N + c))) hCMInt
  have hCMbInt : Γ ⊢[PRAAx] integralRect p CMb c (N + c) :=
    integralRect_subMat p CM u zero c (N + c) N (N + c) (le_refl (u + c))
      (le_congr (ipra_zero_add (N + c)).eqSymm (.eqRefl _) (le_refl (N + c))) hCMInt
  have hQ1tInt : Γ ⊢[PRAAx] integralRect p Q1t u N :=
    integralRect_subMat p CMt zero zero u N u (N + c)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N c)) hCMtInt
  have hQ2tInt : Γ ⊢[PRAAx] integralRect p Q2t u c :=
    integralRect_subMat p CMt zero N u c u (N + c)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u)) (le_refl (N + c)) hCMtInt
  have hCMt_split : Γ ⊢[PRAAx] matEq CMt (hcatMat Q1t Q2t u N c) u (N + c) :=
    matEq_hcat_subMat CMt u N c
  have hCMt_JR : Γ ⊢[PRAAx] matEq (matMul CMt J_R u (N + c) N)
      (hcatMat (matMul Q1t RY u N u) (matAdd (matMul Q1t RZ u N c) Q2t u c) u u c) u N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left J_R u (N + c) N hCMt_split
    have p2 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat Q1t Q2t (hcatMat RY RZ N u c)
      (hcatMat (zeroMat c u) (identityMat c) c u c) u N c N
    have p3 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
      (matMul_hcat_right Q1t RY RZ u N u c)
      (matEq_trans (matMul_hcat_right Q2t (zeroMat c u) (identityMat c) u c u c)
        (matEq_hcatMat (matMul_zero_right u c u Q2t) (matMul_id_right Q2t u c)))
    have p4 : Γ ⊢[PRAAx] _ := matAdd_hcatMat (matMul Q1t RY u N u) (matMul Q1t RZ u N c)
      (zeroMat u u) Q2t u u c
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3
      (matEq_trans p4 (matEq_hcatMat (matAdd_zero_right _ u u) (matEq_refl _ u c)))))
  have hTopRows : Γ ⊢[PRAAx] matEq (subMat MJ zero zero u N) (matMul CMt J_R u (N + c) N) u N :=
    matEq_trans (matEq_subMat (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hMJ_CM)
      (matEq_symm (matMul_subMat_rows CM J_R zero u N (N + c) N
        (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))))
  have hAtl_eq : Γ ⊢[PRAAx] matEq Atl (matMul Q1t RY u N u) u u := by
    have s1 : Γ ⊢[PRAAx] _ := matEq_symm (subMat_subMat MJ zero zero u N zero zero u u
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c)))
    have s2 : Γ ⊢[PRAAx] _ := matEq_of_eq (M := u) (N := u) (subMat_congr (.eqRefl MJ) (ipra_add_zero zero) (ipra_add_zero zero)
      (.eqRefl u) (.eqRefl u))
    have s3 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
      (matEq_trans hTopRows hCMt_JR)
    have s4 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_left_gen (matMul Q1t RY u N u) (matAdd (matMul Q1t RZ u N c) Q2t u c)
      zero u u u c (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
    have s5 : Γ ⊢[PRAAx] _ := matEq_subMat_zero_id (matMul Q1t RY u N u) u u
    exact matEq_trans (matEq_symm s2) (matEq_trans s1 (matEq_trans s3 (matEq_trans s4 s5)))
  have hQ1tRZQ2_zero : Γ ⊢[PRAAx] matEq (matAdd (matMul Q1t RZ u N c) Q2t u c) (zeroMat u c) u c := by
    have t0 : Γ ⊢[PRAAx] _ := matEq_of_eq (M := u) (N := c) (subMat_congr (.eqRefl MJ) (ipra_add_zero zero) (ipra_zero_add u)
      (.eqRefl u) (.eqRefl c))
    have t1 : Γ ⊢[PRAAx] _ := matEq_symm (subMat_subMat MJ zero zero u N zero u u c
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u)) (le_refl (u + c)))
    have t2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_refl (u + c)) (matEq_trans hTopRows hCMt_JR)
    have t3 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_right_gen (matMul Q1t RY u N u)
      (matAdd (matMul Q1t RZ u N c) Q2t u c) zero u u u c
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
    have t4 : Γ ⊢[PRAAx] _ := matEq_subMat_zero_id (matAdd (matMul Q1t RZ u N c) Q2t u c) u c
    have hAtr_eq := matEq_trans (matEq_symm t0) (matEq_trans t1 (matEq_trans t2 (matEq_trans t3 t4)))
    exact matEq_trans (matEq_symm hAtr_eq) hMJ_tr_zero
  have hQ1tRZ_int : Γ ⊢[PRAAx] integralRect p (matMul Q1t RZ u N c) u c :=
    integralRect_congr_matEq p _ _ u c hp (wellFormedRect_matMul Q1t RZ u N c)
      (matEq_eq_matNeg_of_matAdd_zero hQ1tRZQ2_zero)
      (integralRect_matNeg p Q2t u c hp hQ2tInt)
  let CT := matMul Q1t (rowBasisCoord p T M N) u N M
  have hCTInt : Γ ⊢[PRAAx] integralRect p CT u M := integralRect_matMul p Q1t _ u N M hp hQ1tInt hCInt
  have hCT_eq : Γ ⊢[PRAAx] matEq (matMul CT T u M N) (matMul Q1t R u N N) u N :=
    matMul_assoc Q1t (rowBasisCoord p T M N) T u N M N
  have hCTZInt : Γ ⊢[PRAAx] integralRect p (matMul (matMul CT T u M N) Z u N c) u c :=
    integralRect_congr_matEq p _ _ u c hp (wellFormedRect_matMul (matMul CT T u M N) Z u N c)
      (matEq_trans (matMul_congr_left Z u N c hCT_eq) (matMul_assoc Q1t R Z u N N c)) hQ1tRZ_int
  have hFiltFac := filteredRowBasis_universal_factor p T Z CT u M N c hp hNM hCTInt hCTZInt
  let D0 := rowBasis p T M N
  let Q0 := subMat (matMul CT (ratSmithLinv p T M N) u M M) zero zero u N
  let F := matMul (matMul Q0 (ratSmithLinv p (matMul D0 Z N N c) N c) u N N)
    (RationalLocalClearing.clearDiagInvMat p (matMul D0 Z N N c) N c N) u N N
  have hAtl_FDY : Γ ⊢[PRAAx] matEq Atl (matMul F DY u N u) u u := by
    have p1 := hAtl_eq
    have p2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Q1t R Y u N N u)
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_left Y u N u (matEq_symm hCT_eq)
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left Y u N u hFiltFac.andE₂
    have p5 : Γ ⊢[PRAAx] _ := matMul_assoc F D Y u N N u
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))
  have hFDY_nz : Γ ⊢[PRAAx] nonzero (determinant (matMul F DY u N u) u) :=
    nonzero_of_rationalEq hPart_nz.andE₁ (rationalEq_symm (determinant_congr_matEq Atl _ u hAtl_FDY))
  have hLowAtl := rowLatticeVal_le_of_integral_comb p DY F N u hp (ipra_le_add_right u c)
    hFiltFac.andE₁ hFDY_nz
  have hAtl_vc := congr_value p (determinant Atl u) (determinant (matMul F DY u N u) u) hp
    hFDY_nz (determinant_congr_matEq Atl (matMul F DY u N u) u hAtl_FDY)
  -- Bottom c rows of CM multiply VZ to Abr
  have hBotRows : Γ ⊢[PRAAx] matEq (subMat MJ u zero c N) (matMul CMb J_R c (N + c) N) c N :=
    matEq_trans (matEq_subMat (le_refl (u + c))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hMJ_CM)
      (matEq_symm (matMul_subMat_rows CM J_R u c N (N + c) N (le_refl (u + c))))
  let Qb1 := subMat CMb zero zero c N
  let Qb2 := subMat CMb zero N c c
  have hCMb_split : Γ ⊢[PRAAx] matEq CMb (hcatMat Qb1 Qb2 c N c) c (N + c) :=
    matEq_hcat_subMat CMb c N c
  have hCMb_JR : Γ ⊢[PRAAx] matEq (matMul CMb J_R c (N + c) N)
      (hcatMat (matMul Qb1 RY c N u) (matMul CMb VZ c (N + c) c) c u c) c N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left J_R c (N + c) N hCMb_split
    have q2 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat Qb1 Qb2 (hcatMat RY RZ N u c)
      (hcatMat (zeroMat c u) (identityMat c) c u c) c N c N
    have q3 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
      (matMul_hcat_right Qb1 RY RZ c N u c)
      (matEq_trans (matMul_hcat_right Qb2 (zeroMat c u) (identityMat c) c c u c)
        (matEq_hcatMat (matMul_zero_right c c u Qb2) (matMul_id_right Qb2 c c)))
    have q4 : Γ ⊢[PRAAx] _ := matAdd_hcatMat (matMul Qb1 RY c N u) (matMul Qb1 RZ c N c)
      (zeroMat c u) Qb2 c u c
    have hRight : Γ ⊢[PRAAx] matEq (matAdd (matMul Qb1 RZ c N c) Qb2 c c)
        (matMul CMb VZ c (N + c) c) c c := by
      have r1 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
        (matEq_refl (matMul Qb1 RZ c N c) c c) (matEq_symm (matMul_id_right Qb2 c c))
      have r2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_hcat_vcat Qb1 Qb2 RZ (identityMat c) c N c c)
      have r3 : Γ ⊢[PRAAx] _ := matMul_congr_left VZ c (N + c) c (matEq_symm hCMb_split)
      exact matEq_trans r1 (matEq_trans r2 r3)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4
      (matEq_hcatMat (matAdd_zero_right _ c u) hRight))))
  have hAbr_VZ : Γ ⊢[PRAAx] matEq Abr (matMul CMb VZ c (N + c) c) c c := by
    have s0 : Γ ⊢[PRAAx] _ := matEq_of_eq (M := c) (N := c) (subMat_congr (.eqRefl MJ) (ipra_add_zero u) (ipra_zero_add u)
      (.eqRefl c) (.eqRefl c))
    have s1 : Γ ⊢[PRAAx] _ := matEq_symm (subMat_subMat MJ u zero c N zero u c c
      (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c)) (le_refl (u + c)))
    have s2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_refl (u + c)) (matEq_trans hBotRows hCMb_JR)
    have s3 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_right_gen (matMul Qb1 RY c N u) (matMul CMb VZ c (N + c) c)
      zero c c u c (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c))
    have s4 : Γ ⊢[PRAAx] _ := matEq_subMat_zero_id (matMul CMb VZ c (N + c) c) c c
    exact matEq_trans (matEq_symm s0) (matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4)))
  have hCMbVZ_nz : Γ ⊢[PRAAx] nonzero (determinant (matMul CMb VZ c (N + c) c) c) :=
    nonzero_of_rationalEq hPart_nz.andE₂ (rationalEq_symm (determinant_congr_matEq Abr _ c hAbr_VZ))
  have hLowAbr := rowLatticeVal_le_of_integral_comb p VZ CMb (N + c) c hp (ipra_le_add_left c N)
    hCMbInt hCMbVZ_nz
  have hAbr_vc := congr_value p (determinant Abr c) (determinant (matMul CMb VZ c (N + c) c) c) hp
    hCMbVZ_nz (determinant_congr_matEq Abr (matMul CMb VZ c (N + c) c) c hAbr_VZ)
  have hJR_ge : Γ ⊢[PRAAx] zle (rowLatticeVal p DY N u - ZT.ofNat (auxClearCost p T Z M N c))
      (rowLatticeVal p J_R (N + c) N) := by
    have hs := zle_add hLowAtl.andE₂ hLowAbr.andE₂
    refine zle_congr ?_ ?_ hs
    · refine ZT.derive ?_
      have ea := ZT.toZ_eq hVZ.andE₂
      simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_ofNat, auxClearCost] at ea ⊢
      linear_combination ea
    · refine ZT.derive ?_
      have eaf := ZT.toZ_eq hAtl_vc.andE₂
      have eab := ZT.toZ_eq hAbr_vc.andE₂
      have emv := ZT.toZ_eq hMJ_vc.andE₂
      have emm := ZT.toZ_eq hMJ_vm.andE₂
      have emj := ZT.toZ_eq hMJ_val.andE₂
      have epc := ZT.toZ_eq hPval.andE₂
      have epu := ZT.toZ_eq hPval_cu.andE₂
      have esu := ZT.toZ_eq hSpUnit.andE₂
      have elu := ZT.toZ_eq hLJunit.andE₂
      have ebj := ZT.toZ_eq hBJdet.andE₂
      rw [ZT.toZ_add] at emm emj epu
      rw [ZT.toZ_ofNat] at esu elu
      simp only [LeanProofs.IPRA.Q.mk_zero, map_zero, ZT.toZ_add] at esu elu ⊢
      linear_combination -eaf - eab - emm - emv + emj + epc + epu + esu + elu + ebj
  have hJReq : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p J_R (N + c) N)
      (rowLatticeVal p DY N u - ZT.ofNat (auxClearCost p T Z M N c)) :=
    zle_antisymm hJR_le hJR_ge
  -- Step 1: transfer between J ((M + c) × N) and J_R ((N + c) × N)
  let C := rowBasisCoord p T M N
  let S := rowBasisSpan p T M N
  let E1 := vcatMat (hcatMat C (zeroMat N c) N M c)
    (hcatMat (zeroMat c M) (identityMat c) c M c) N c (M + c)
  let E2 := vcatMat (hcatMat S (zeroMat M c) M N c)
    (hcatMat (zeroMat c N) (identityMat c) c N c) M c (N + c)
  have hE1Int : Γ ⊢[PRAAx] integralRect p E1 (N + c) (M + c) :=
    integralRect_vcatMat p (hcatMat C (zeroMat N c) N M c)
      (hcatMat (zeroMat c M) (identityMat c) c M c) N c (M + c)
      (integralRect_hcatMat p C (zeroMat N c) N M c hCInt (integralRect_zeroMat p N c hp))
      (integralRect_hcatMat p (zeroMat c M) (identityMat c) c M c
        (integralRect_zeroMat p c M hp) (integralRect_identityMat p c hp))
  have hE2Int : Γ ⊢[PRAAx] integralRect p E2 (M + c) (N + c) :=
    integralRect_vcatMat p (hcatMat S (zeroMat M c) M N c)
      (hcatMat (zeroMat c N) (identityMat c) c N c) M c (N + c)
      (integralRect_hcatMat p S (zeroMat M c) M N c hSInt (integralRect_zeroMat p M c hp))
      (integralRect_hcatMat p (zeroMat c N) (identityMat c) c N c
        (integralRect_zeroMat p c N hp) (integralRect_identityMat p c hp))
  have hE1J : Γ ⊢[PRAAx] matEq J_R (matMul E1 J (N + c) (M + c) N) (N + c) N :=
    matEq_symm (matMul_quotientStackMat C T Y Z N M u c)
  have hE2JR : Γ ⊢[PRAAx] matEq J (matMul E2 J_R (M + c) (N + c) N) (M + c) N := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_quotientStackMat S R Y Z M N u c)
    have hSY : Γ ⊢[PRAAx] matEq (matMul T Y M N u) (matMul (matMul S R M N N) Y M N u) M u :=
      matMul_congr_left Y M N u hSpan
    have hSZ : Γ ⊢[PRAAx] matEq (matMul T Z M N c) (matMul (matMul S R M N N) Z M N c) M c :=
      matMul_congr_left Z M N c hSpan
    exact matEq_trans (matEq_vcatMat (matEq_hcatMat hSY hSZ) (matEq_refl _ c N)) q1
  have hMc_le := ipra_add_le_add_right (c := c) hNM
  have h12 := rowLatticeVal_antitone p J_R J E1 (N + c) (M + c) N hp
    (ipra_le_add_right N c) (le_trans (ipra_le_add_right N c) hMc_le) hE1Int hE1J hrankJR
  have h21 := rowLatticeVal_antitone p J J_R E2 (M + c) (N + c) N hp
    (le_trans (ipra_le_add_right N c) hMc_le) (ipra_le_add_right N c) hE2Int hE2JR h12.andE₁
  refine .andI h12.andE₁ (ZT.derive ?_)
  have ej := ZT.toZ_eq (zle_antisymm h12.andE₂ h21.andE₂)
  have ejr := ZT.toZ_eq hJReq
  dsimp only [filteredRowCost]
  simp only [ZT.toZ_sub, ZT.toZ_add] at ej ejr ⊢
  linear_combination ej + ejr

theorem fixedGainStackMat_val_eq (p T Y Z M u c : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M) :
    let N := u + c
    let Jk := fixedGainStackMat p T Y Z M u c k
    Γ ⊢[PRAAx] hasFullColRank p Jk (M + N) N ⋏
      ZT.eq (ZT.ofNat u * k + rowLatticeVal p Jk (M + N) N - rowLatticeVal p T M N)
        (filteredStackGain p T Y Z M u c k) := by
  intro N Jk
  let s := ratio p k.neg k.pos
  let R := rowBasis p T M N
  let Jk_R := fixedGainStackMat p R Y Z N u c k
  let D := filteredRowBasis p T Z M N c
  let RY := matMul R Y N N u
  let RZ := matMul R Z N N c
  let DY := matMul D Y N N u
  let DZ := matMul D Z N N c
  let Wclr := rowClearMat p RZ N c
  let TkDY := vcatMat (scaleMat s DY N u) (identityMat u) N u u
  let VZ := vcatMat RZ (identityMat c) N c c
  have hSpan := rowBasis_span_eq p T M N hp hNM
  have hCInt := rowBasisCoord_integral p T M N hp hNM
  have hSInt := rowBasisSpan_integral p T M N hp hNM
  have hWInt := rowClearMat_integral p RZ N c hp
  have hDZInt := filteredRowBasis_clears_aux p T Z M N c hp
  have hTk := optCarryCost_eq_neg_rowLatticeVal p DY N u k hp
  have hVZ := rowLatticeVal_vcat_id_bot p RZ N c hp
  have hTkDet := rowBasis_det_val p TkDY (N + u) u hp (ipra_le_add_left u N) hTk.andE₁
  have hVZDet := rowBasis_det_val p VZ (N + c) c hp (ipra_le_add_left c N) hVZ.andE₁
  -- Step 2: upper bound on Jk_R via Cup
  let Kk := rowBasisCoord p TkDY (N + u) u
  let Kk1 := subMat Kk zero zero u N
  let Kk2 := subMat Kk zero N u u
  have hKkInt := rowBasisCoord_integral p TkDY (N + u) u hp (ipra_le_add_left u N)
  have hKk1Int : Γ ⊢[PRAAx] integralRect p Kk1 u N :=
    integralRect_subMat p Kk zero zero u N u (N + u)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N u)) hKkInt
  have hKk2Int : Γ ⊢[PRAAx] integralRect p Kk2 u u :=
    integralRect_subMat p Kk zero N u u u (N + u)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u)) (le_refl (N + u)) hKkInt
  let C1 := matMul Kk1 Wclr u N N
  let C2R := matNeg (matMul Kk1 DZ u N c) u c
  let Ctop := hcatMat C1 (hcatMat Kk2 C2R u u c) u N (u + c)
  let Cbot0 := rowBasisCoord p VZ (N + c) c
  let Cb1 := subMat Cbot0 zero zero c N
  let Cb2 := subMat Cbot0 zero N c c
  let Cbot := hcatMat Cb1 (hcatMat (zeroMat c u) Cb2 c u c) c N (u + c)
  let Cup := vcatMat Ctop Cbot u c (N + N)
  have hC1Int : Γ ⊢[PRAAx] integralRect p C1 u N := integralRect_matMul p Kk1 Wclr u N N hp hKk1Int hWInt
  have hC2RInt : Γ ⊢[PRAAx] integralRect p C2R u c :=
    integralRect_matNeg p (matMul Kk1 DZ u N c) u c hp
      (integralRect_matMul p Kk1 DZ u N c hp hKk1Int hDZInt)
  have hCbot0Int := rowBasisCoord_integral p VZ (N + c) c hp (ipra_le_add_left c N)
  have hCb1Int : Γ ⊢[PRAAx] integralRect p Cb1 c N :=
    integralRect_subMat p Cbot0 zero zero c N c (N + c)
      (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N c)) hCbot0Int
  have hCb2Int : Γ ⊢[PRAAx] integralRect p Cb2 c c :=
    integralRect_subMat p Cbot0 zero N c c c (N + c)
      (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c)) (le_refl (N + c)) hCbot0Int
  have hCupInt : Γ ⊢[PRAAx] integralRect p Cup N (N + N) :=
    integralRect_vcatMat p Ctop Cbot u c (N + N)
      (integralRect_hcatMat p C1 (hcatMat Kk2 C2R u u c) u N (u + c) hC1Int
        (integralRect_hcatMat p Kk2 C2R u u c hKk2Int hC2RInt))
      (integralRect_hcatMat p Cb1 (hcatMat (zeroMat c u) Cb2 c u c) c N (u + c) hCb1Int
        (integralRect_hcatMat p (zeroMat c u) Cb2 c u c (integralRect_zeroMat p c u hp) hCb2Int))
  have hCtop_Jk : Γ ⊢[PRAAx] matEq (matMul Ctop Jk_R u (N + N) N)
      (hcatMat (rowBasis p TkDY (N + u) u) (zeroMat u c) u u c) u N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat_id_right C1 Kk2 C2R (scaleMat s RY N u) RZ u N u c
    have hL1 : Γ ⊢[PRAAx] matEq (matAdd (matMul C1 (scaleMat s RY N u) u N u) Kk2 u u)
        (rowBasis p TkDY (N + u) u) u u := by
      have s1 : Γ ⊢[PRAAx] _ := scaleMat_mul_left s Wclr RY N N u
      have s2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl s) (matEq_symm (matMul_assoc Wclr R Y N N N u))
      have s0 : Γ ⊢[PRAAx] matEq (matMul C1 (scaleMat s RY N u) u N u)
          (matMul Kk1 (scaleMat s DY N u) u N u) u u :=
        matEq_trans (matMul_assoc Kk1 Wclr (scaleMat s RY N u) u N N u)
          (matMul_congr_right Kk1 u N u (matEq_trans s1 s2))
      have s4 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq s0 (matEq_refl Kk2 u u)
      have s5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_hcat_vcat_id_bot Kk1 Kk2 (scaleMat s DY N u) N u)
      have s6 : Γ ⊢[PRAAx] _ := matMul_congr_left TkDY u (N + u) u (matEq_symm (matEq_hcat_subMat Kk u N u))
      exact matEq_trans s4 (matEq_trans s5 s6)
    have hR1 : Γ ⊢[PRAAx] matEq (matAdd (matMul C1 RZ u N c) C2R u c) (zeroMat u c) u c := by
      have t1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_assoc Kk1 Wclr RZ u N N c)
        (matMul_congr_right Kk1 u N c (matEq_symm (matMul_assoc Wclr R Z N N N c)))
      exact matEq_trans (RationalBlockTriangular.matAdd_congr_matEq t1 (matEq_refl C2R u c))
        (matAdd_neg_cancel (matMul Kk1 DZ u N c) u c)
    exact matEq_trans p1 (matEq_hcatMat hL1 hR1)
  let Abl_k := matMul Cb1 (scaleMat s RY N u) c N u
  have hCbot_Jk : Γ ⊢[PRAAx] matEq (matMul Cbot Jk_R c (N + N) N)
      (hcatMat Abl_k (rowBasis p VZ (N + c) c) c u c) c N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat_id_right Cb1 (zeroMat c u) Cb2 (scaleMat s RY N u) RZ c N u c
    have hL2 : Γ ⊢[PRAAx] matEq (matAdd Abl_k (zeroMat c u) c u) Abl_k c u := matAdd_zero_right Abl_k c u
    have hR2 : Γ ⊢[PRAAx] matEq (matAdd (matMul Cb1 RZ c N c) Cb2 c c) (rowBasis p VZ (N + c) c) c c := by
      have r1 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq
        (matEq_refl (matMul Cb1 RZ c N c) c c) (matEq_symm (matMul_id_right Cb2 c c))
      have r2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_hcat_vcat Cb1 Cb2 RZ (identityMat c) c N c c)
      have r3 : Γ ⊢[PRAAx] _ := matMul_congr_left VZ c (N + c) c (matEq_symm (matEq_hcat_subMat Cbot0 c N c))
      exact matEq_trans r1 (matEq_trans r2 r3)
    exact matEq_trans q1 (matEq_hcatMat hL2 hR2)
  have hCup_tri : Γ ⊢[PRAAx] matEq (matMul Cup Jk_R N (N + N) N)
      (blockLowerTri (rowBasis p TkDY (N + u) u) Abl_k (rowBasis p VZ (N + c) c) u c) N N :=
    matEq_trans (matMul_vcat_left Ctop Cbot Jk_R u c (N + N) N)
      (matEq_trans (matEq_vcatMat hCtop_Jk hCbot_Jk)
        (matEq_vcat_hcat_blockLowerTri (rowBasis p TkDY (N + u) u) Abl_k (rowBasis p VZ (N + c) c) u c))
  have hCup_detEq := rationalEq_trans (determinant_congr_matEq _ _ N hCup_tri)
    (determinant_blockLowerTri (rowBasis p TkDY (N + u) u) Abl_k (rowBasis p VZ (N + c) c) u c)
  have hCup_vm := value_multiply p (determinant (rowBasis p TkDY (N + u) u) u)
    (determinant (rowBasis p VZ (N + c) c) c) hp hTkDet.andE₁ hVZDet.andE₁
  have hCup_det := congr_value p (determinant (matMul Cup Jk_R N (N + N) N) N) _
    hp hCup_vm.andE₁ hCup_detEq
  have hUpperJkR := rowLatticeVal_le_of_integral_comb p Jk_R Cup (N + N) N hp
    (ipra_le_add_right N N) hCupInt hCup_det.andE₁
  have hrankJkR := hUpperJkR.andE₁
  have hJkR_le : Γ ⊢[PRAAx] zle (rowLatticeVal p Jk_R (N + N) N)
      (-(ZT.ofNat (filteredCarryCost p T Y Z M u c k)) - ZT.ofNat (auxClearCost p T Z M N c)) := by
    refine zle_congr (zt_eq_refl _) ?_ hUpperJkR.andE₂
    refine ZT.derive ?_
    have ec := ZT.toZ_eq hCup_det.andE₂
    have ev := ZT.toZ_eq hCup_vm.andE₂
    have etd := ZT.toZ_eq hTkDet.andE₂
    have etk := ZT.toZ_eq hTk.andE₂
    have evd := ZT.toZ_eq hVZDet.andE₂
    have evz := ZT.toZ_eq hVZ.andE₂
    rw [ZT.toZ_add] at ev
    dsimp only [filteredCarryCost]
    simp only [ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_ofNat, auxClearCost] at etk evz ⊢
    linear_combination ec + ev + etd + etk + evd + evz
  -- Step 3: lower bound on Jk_R
  let BJ := rowBasis p Jk_R (N + N) N
  let CJ := rowBasisCoord p Jk_R (N + N) N
  let BJR := subMat BJ zero u N c
  let LJ := ratSmithL p BJR (c + u) c
  let P := matMul (shiftPermMat c u) LJ (c + u) (c + u) (c + u)
  let MJ := matMul P BJ N N N
  let CM := matMul P CJ N N (N + N)
  have hBJdet := rowBasis_det_val p Jk_R (N + N) N hp (ipra_le_add_right N N) hrankJkR
  have hCJInt := rowBasisCoord_integral p Jk_R (N + N) N hp (ipra_le_add_right N N)
  have hSpUnit := shiftPermMat_det_val p c u hp
  have hLJunit := unimodular_det_unit p LJ (ratSmithLinv p BJR (c + u) c) (c + u) hp
    (rat_local_smith_unimodular_left p BJR (c + u) c hp)
  have hPInt_cu : Γ ⊢[PRAAx] integralRect p P (c + u) (c + u) :=
    integralRect_matMul p (shiftPermMat c u) LJ (c + u) (c + u) (c + u) hp
      (integralRect_shiftPermMat p c u hp)
      (rat_local_smith_unimodular_left p BJR (c + u) c hp).andE₁
  have hPInt : Γ ⊢[PRAAx] integralRect p P N N :=
    integralRect_congr_dims (ipra_add_comm c u) (ipra_add_comm c u) hPInt_cu
  have hPval_cu := det_val_mul_right hp hSpUnit.andE₁ hLJunit.andE₁
  have hPval := congr_value p (determinant P N) (determinant P (c + u)) hp hPval_cu.andE₁
    (rationalEq_of_eq (determinant_congr (.eqRefl P) (ipra_add_comm u c)))
  have hMJ_val := det_val_mul_right hp hPval.andE₁ hBJdet.andE₁
  have hCMInt : Γ ⊢[PRAAx] integralRect p CM N (N + N) :=
    integralRect_matMul p P CJ N N (N + N) hp hPInt hCJInt
  have hMJ_CM : Γ ⊢[PRAAx] matEq MJ (matMul CM Jk_R N (N + N) N) N N :=
    matEq_symm (matMul_assoc P CJ Jk_R N N (N + N) N)
  have hMJ_tr_zero : Γ ⊢[PRAAx] matEq (subMat MJ zero u u c) (zeroMat u c) u c :=
    matEq_shiftPerm_ratSmithL_tr_zero p BJ u c hp
  have hMJ_tri := matEq_blockLowerTri_of_subMat_zero MJ u c hMJ_tr_zero
  let Atl := subMat MJ zero zero u u
  let Abl_m := subMat MJ u zero c u
  let Abr := subMat MJ u u c c
  have hMJ_detEq := rationalEq_trans (determinant_congr_matEq _ _ N hMJ_tri)
    (determinant_blockLowerTri Atl Abl_m Abr u c)
  have hMJ_nz := nonzero_of_rationalEq hMJ_val.andE₁ (rationalEq_symm hMJ_detEq)
  have hPart_nz := (nonzero_multiply_iff (determinant Atl u) (determinant Abr c)).iffMp hMJ_nz
  have hMJ_vm := value_multiply p (determinant Atl u) (determinant Abr c) hp
    hPart_nz.andE₁ hPart_nz.andE₂
  have hMJ_vc := congr_value p (determinant MJ N) _ hp hMJ_vm.andE₁ hMJ_detEq
  let CMt := subMat CM zero zero u (N + N)
  let CMb := subMat CM u zero c (N + N)
  let Q1t := subMat CMt zero zero u N
  let Q2tL := subMat CMt zero N u u
  let Q2tR := subMat CMt zero (N + u) u c
  have hCMtInt : Γ ⊢[PRAAx] integralRect p CMt u (N + N) :=
    integralRect_subMat p CM zero zero u (N + N) N (N + N)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
      (le_congr (ipra_zero_add (N + N)).eqSymm (.eqRefl _) (le_refl (N + N))) hCMInt
  have hCMbInt : Γ ⊢[PRAAx] integralRect p CMb c (N + N) :=
    integralRect_subMat p CM u zero c (N + N) N (N + N) (le_refl (u + c))
      (le_congr (ipra_zero_add (N + N)).eqSymm (.eqRefl _) (le_refl (N + N))) hCMInt
  have hQ1tInt : Γ ⊢[PRAAx] integralRect p Q1t u N :=
    integralRect_subMat p CMt zero zero u N u (N + N)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)) hCMtInt
  have hQ2tLInt : Γ ⊢[PRAAx] integralRect p Q2tL u u :=
    integralRect_subMat p CMt zero N u u u (N + N)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (ipra_add_le_add_left (ipra_le_add_right u c)) hCMtInt
  have hQ2tRInt : Γ ⊢[PRAAx] integralRect p Q2tR u c :=
    integralRect_subMat p CMt zero (N + u) u c u (N + N)
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (ipra_add_assoc N u c).eqSymm (.eqRefl _) (le_refl (N + N))) hCMtInt
  have hCMt_split : Γ ⊢[PRAAx] _ := matEq_hcat3_subMat CMt u N u c
  have hCMt_Jk : Γ ⊢[PRAAx] matEq (matMul CMt Jk_R u (N + N) N)
      (hcatMat (matAdd (matMul Q1t (scaleMat s RY N u) u N u) Q2tL u u)
        (matAdd (matMul Q1t RZ u N c) Q2tR u c) u u c) u N :=
    matEq_trans (matMul_congr_left Jk_R u (N + N) N hCMt_split)
      (matMul_hcat_vcat_id_right Q1t Q2tL Q2tR (scaleMat s RY N u) RZ u N u c)
  have hTopRows : Γ ⊢[PRAAx] matEq (subMat MJ zero zero u N) (matMul CMt Jk_R u (N + N) N) u N :=
    matEq_trans (matEq_subMat (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hMJ_CM)
      (matEq_symm (matMul_subMat_rows CM Jk_R zero u N (N + N) N
        (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))))
  have hAtl_eq : Γ ⊢[PRAAx] matEq Atl (matAdd (matMul Q1t (scaleMat s RY N u) u N u) Q2tL u u) u u := by
    have s0 : Γ ⊢[PRAAx] _ := matEq_of_eq (M := u) (N := u) (subMat_congr (.eqRefl MJ) (ipra_add_zero zero) (ipra_add_zero zero)
      (.eqRefl u) (.eqRefl u))
    have s1 : Γ ⊢[PRAAx] _ := matEq_symm (subMat_subMat MJ zero zero u N zero zero u u
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c)))
    have s2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c))
      (matEq_trans hTopRows hCMt_Jk)
    have s3 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_left_gen (matAdd (matMul Q1t (scaleMat s RY N u) u N u) Q2tL u u)
      (matAdd (matMul Q1t RZ u N c) Q2tR u c) zero u u u c
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
    have s4 : Γ ⊢[PRAAx] _ := matEq_subMat_zero_id (matAdd (matMul Q1t (scaleMat s RY N u) u N u) Q2tL u u) u u
    exact matEq_trans (matEq_symm s0) (matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4)))
  have hQ1tRZ_zero : Γ ⊢[PRAAx] matEq (matAdd (matMul Q1t RZ u N c) Q2tR u c) (zeroMat u c) u c := by
    have t0 : Γ ⊢[PRAAx] _ := matEq_of_eq (M := u) (N := c) (subMat_congr (.eqRefl MJ) (ipra_add_zero zero) (ipra_zero_add u)
      (.eqRefl u) (.eqRefl c))
    have t1 : Γ ⊢[PRAAx] _ := matEq_symm (subMat_subMat MJ zero zero u N zero u u c
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u)) (le_refl (u + c)))
    have t2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_refl (u + c)) (matEq_trans hTopRows hCMt_Jk)
    have t3 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_right_gen (matAdd (matMul Q1t (scaleMat s RY N u) u N u) Q2tL u u)
      (matAdd (matMul Q1t RZ u N c) Q2tR u c) zero u u u c
      (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u))
    have t4 : Γ ⊢[PRAAx] _ := matEq_subMat_zero_id (matAdd (matMul Q1t RZ u N c) Q2tR u c) u c
    exact matEq_trans (matEq_symm (matEq_trans (matEq_symm t0)
      (matEq_trans t1 (matEq_trans t2 (matEq_trans t3 t4))))) hMJ_tr_zero
  have hQ1tRZ_int : Γ ⊢[PRAAx] integralRect p (matMul Q1t RZ u N c) u c :=
    integralRect_congr_matEq p _ _ u c hp (wellFormedRect_matMul Q1t RZ u N c)
      (matEq_eq_matNeg_of_matAdd_zero hQ1tRZ_zero)
      (integralRect_matNeg p Q2tR u c hp hQ2tRInt)
  let CT := matMul Q1t (rowBasisCoord p T M N) u N M
  have hCTInt : Γ ⊢[PRAAx] integralRect p CT u M := integralRect_matMul p Q1t _ u N M hp hQ1tInt hCInt
  have hCT_eq : Γ ⊢[PRAAx] matEq (matMul CT T u M N) (matMul Q1t R u N N) u N :=
    matMul_assoc Q1t (rowBasisCoord p T M N) T u N M N
  have hCTZInt : Γ ⊢[PRAAx] integralRect p (matMul (matMul CT T u M N) Z u N c) u c :=
    integralRect_congr_matEq p _ _ u c hp (wellFormedRect_matMul (matMul CT T u M N) Z u N c)
      (matEq_trans (matMul_congr_left Z u N c hCT_eq) (matMul_assoc Q1t R Z u N N c)) hQ1tRZ_int
  have hFiltFac := filteredRowBasis_universal_factor p T Z CT u M N c hp hNM hCTInt hCTZInt
  let D0 := rowBasis p T M N
  let Q0 := subMat (matMul CT (ratSmithLinv p T M N) u M M) zero zero u N
  let F := matMul (matMul Q0 (ratSmithLinv p (matMul D0 Z N N c) N c) u N N)
    (RationalLocalClearing.clearDiagInvMat p (matMul D0 Z N N c) N c N) u N N
  let CF := hcatMat F Q2tL u N u
  have hCFInt : Γ ⊢[PRAAx] integralRect p CF u (N + u) :=
    integralRect_hcatMat p F Q2tL u N u hFiltFac.andE₁ hQ2tLInt
  have hAtl_Tk : Γ ⊢[PRAAx] matEq Atl (matMul CF TkDY u (N + u) u) u u := by
    have hQ1tRY_FDY : Γ ⊢[PRAAx] matEq (matMul Q1t RY u N u) (matMul F DY u N u) u u :=
      matEq_trans (matEq_symm (matMul_assoc Q1t R Y u N N u))
        (matEq_trans (matMul_congr_left Y u N u (matEq_symm hCT_eq))
          (matEq_trans (matMul_congr_left Y u N u hFiltFac.andE₂) (matMul_assoc F D Y u N N u)))
    have hScale : Γ ⊢[PRAAx] matEq (matMul Q1t (scaleMat s RY N u) u N u)
        (matMul F (scaleMat s DY N u) u N u) u u :=
      matEq_trans (scaleMat_mul_left s Q1t RY u N u)
        (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) hQ1tRY_FDY)
          (matEq_symm (scaleMat_mul_left s F DY u N u)))
    exact matEq_trans hAtl_eq (matEq_trans (RationalBlockTriangular.matAdd_congr_matEq hScale
      (matEq_refl Q2tL u u)) (matEq_symm (matMul_hcat_vcat_id_bot F Q2tL (scaleMat s DY N u) N u)))
  have hTk_nz : Γ ⊢[PRAAx] nonzero (determinant (matMul CF TkDY u (N + u) u) u) :=
    nonzero_of_rationalEq hPart_nz.andE₁ (rationalEq_symm (determinant_congr_matEq Atl _ u hAtl_Tk))
  have hLowAtl := rowLatticeVal_le_of_integral_comb p TkDY CF (N + u) u hp (ipra_le_add_left u N)
    hCFInt hTk_nz
  have hAtl_vc := congr_value p (determinant Atl u) (determinant (matMul CF TkDY u (N + u) u) u) hp
    hTk_nz (determinant_congr_matEq Atl (matMul CF TkDY u (N + u) u) u hAtl_Tk)
  -- Bottom c rows of CM multiply VZ to Abr
  let Qb1 := subMat CMb zero zero c N
  let Qb2L := subMat CMb zero N c u
  let Qb2R := subMat CMb zero (N + u) c c
  let CG := hcatMat Qb1 Qb2R c N c
  have hQb1Int : Γ ⊢[PRAAx] integralRect p Qb1 c N :=
    integralRect_subMat p CMb zero zero c N c (N + N)
      (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)) hCMbInt
  have hQb2RInt : Γ ⊢[PRAAx] integralRect p Qb2R c c :=
    integralRect_subMat p CMb zero (N + u) c c c (N + N)
      (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_congr (ipra_add_assoc N u c).eqSymm (.eqRefl _) (le_refl (N + N))) hCMbInt
  have hCGInt : Γ ⊢[PRAAx] integralRect p CG c (N + c) :=
    integralRect_hcatMat p Qb1 Qb2R c N c hQb1Int hQb2RInt
  have hBotRows : Γ ⊢[PRAAx] matEq (subMat MJ u zero c N) (matMul CMb Jk_R c (N + N) N) c N :=
    matEq_trans (matEq_subMat (le_refl (u + c))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hMJ_CM)
      (matEq_symm (matMul_subMat_rows CM Jk_R u c N (N + N) N (le_refl (u + c))))
  have hCMb_Jk : Γ ⊢[PRAAx] matEq (matMul CMb Jk_R c (N + N) N)
      (hcatMat (matAdd (matMul Qb1 (scaleMat s RY N u) c N u) Qb2L c u)
        (matMul CG VZ c (N + c) c) c u c) c N :=
    matEq_trans (matMul_congr_left Jk_R c (N + N) N (matEq_hcat3_subMat CMb c N u c))
      (matEq_trans (matMul_hcat_vcat_id_right Qb1 Qb2L Qb2R (scaleMat s RY N u) RZ c N u c)
        (matEq_hcatMat (matEq_refl _ c u) (matEq_symm (matMul_hcat_vcat_id_bot Qb1 Qb2R RZ N c))))
  have hAbr_VZ : Γ ⊢[PRAAx] matEq Abr (matMul CG VZ c (N + c) c) c c := by
    have s0 : Γ ⊢[PRAAx] _ := matEq_of_eq (M := c) (N := c) (subMat_congr (.eqRefl MJ) (ipra_add_zero u) (ipra_zero_add u)
      (.eqRefl c) (.eqRefl c))
    have s1 : Γ ⊢[PRAAx] _ := matEq_symm (subMat_subMat MJ u zero c N zero u c c
      (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c)) (le_refl (u + c)))
    have s2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_refl (u + c)) (matEq_trans hBotRows hCMb_Jk)
    have s3 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_right_gen
      (matAdd (matMul Qb1 (scaleMat s RY N u) c N u) Qb2L c u)
      (matMul CG VZ c (N + c) c) zero c c u c
      (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c))
    have s4 : Γ ⊢[PRAAx] _ := matEq_subMat_zero_id (matMul CG VZ c (N + c) c) c c
    exact matEq_trans (matEq_symm s0) (matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4)))
  have hCGVZ_nz : Γ ⊢[PRAAx] nonzero (determinant (matMul CG VZ c (N + c) c) c) :=
    nonzero_of_rationalEq hPart_nz.andE₂ (rationalEq_symm (determinant_congr_matEq Abr _ c hAbr_VZ))
  have hLowAbr := rowLatticeVal_le_of_integral_comb p VZ CG (N + c) c hp (ipra_le_add_left c N)
    hCGInt hCGVZ_nz
  have hAbr_vc := congr_value p (determinant Abr c) (determinant (matMul CG VZ c (N + c) c) c) hp
    hCGVZ_nz (determinant_congr_matEq Abr (matMul CG VZ c (N + c) c) c hAbr_VZ)
  have hJkR_ge : Γ ⊢[PRAAx] zle
      (-(ZT.ofNat (filteredCarryCost p T Y Z M u c k)) - ZT.ofNat (auxClearCost p T Z M N c))
      (rowLatticeVal p Jk_R (N + N) N) := by
    have hs := zle_add hLowAtl.andE₂ hLowAbr.andE₂
    refine zle_congr ?_ ?_ hs
    · refine ZT.derive ?_
      have etk := ZT.toZ_eq hTk.andE₂
      have evz := ZT.toZ_eq hVZ.andE₂
      dsimp only [filteredCarryCost]
      simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_ofNat, auxClearCost] at etk evz ⊢
      linear_combination etk + evz
    · refine ZT.derive ?_
      have eaf := ZT.toZ_eq hAtl_vc.andE₂
      have eab := ZT.toZ_eq hAbr_vc.andE₂
      have emv := ZT.toZ_eq hMJ_vc.andE₂
      have emm := ZT.toZ_eq hMJ_vm.andE₂
      have emj := ZT.toZ_eq hMJ_val.andE₂
      have epc := ZT.toZ_eq hPval.andE₂
      have epu := ZT.toZ_eq hPval_cu.andE₂
      have esu := ZT.toZ_eq hSpUnit.andE₂
      have elu := ZT.toZ_eq hLJunit.andE₂
      have ebj := ZT.toZ_eq hBJdet.andE₂
      rw [ZT.toZ_add] at emm emj epu
      rw [ZT.toZ_ofNat] at esu elu
      simp only [LeanProofs.IPRA.Q.mk_zero, map_zero, ZT.toZ_add] at esu elu ⊢
      linear_combination -eaf - eab - emm - emv + emj + epc + epu + esu + elu + ebj
  have hJkReq : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p Jk_R (N + N) N)
      (-(ZT.ofNat (filteredCarryCost p T Y Z M u c k)) - ZT.ofNat (auxClearCost p T Z M N c)) :=
    zle_antisymm hJkR_le hJkR_ge
  -- Step 1: transfer between Jk ((M + N) × N) and Jk_R ((N + N) × N)
  let C := rowBasisCoord p T M N
  let S := rowBasisSpan p T M N
  let E1 := vcatMat (hcatMat C (zeroMat N N) N M N)
    (hcatMat (zeroMat N M) (identityMat N) N M N) N N (M + N)
  let E2 := vcatMat (hcatMat S (zeroMat M N) M N N)
    (hcatMat (zeroMat N N) (identityMat N) N N N) M N (N + N)
  have hE1Int : Γ ⊢[PRAAx] integralRect p E1 (N + N) (M + N) :=
    integralRect_vcatMat p (hcatMat C (zeroMat N N) N M N)
      (hcatMat (zeroMat N M) (identityMat N) N M N) N N (M + N)
      (integralRect_hcatMat p C (zeroMat N N) N M N hCInt (integralRect_zeroMat p N N hp))
      (integralRect_hcatMat p (zeroMat N M) (identityMat N) N M N
        (integralRect_zeroMat p N M hp) (integralRect_identityMat p N hp))
  have hE2Int : Γ ⊢[PRAAx] integralRect p E2 (M + N) (N + N) :=
    integralRect_vcatMat p (hcatMat S (zeroMat M N) M N N)
      (hcatMat (zeroMat N N) (identityMat N) N N N) M N (N + N)
      (integralRect_hcatMat p S (zeroMat M N) M N N hSInt (integralRect_zeroMat p M N hp))
      (integralRect_hcatMat p (zeroMat N N) (identityMat N) N N N
        (integralRect_zeroMat p N N hp) (integralRect_identityMat p N hp))
  have hE1J : Γ ⊢[PRAAx] matEq Jk_R (matMul E1 Jk (N + N) (M + N) N) (N + N) N :=
    matEq_symm (matMul_fixedGainStackMat p C T Y Z N M u c k)
  have hE2JR : Γ ⊢[PRAAx] matEq Jk (matMul E2 Jk_R (M + N) (N + N) N) (M + N) N := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_fixedGainStackMat p S R Y Z M N u c k)
    have hSY : Γ ⊢[PRAAx] matEq (matMul T Y M N u) (matMul (matMul S R M N N) Y M N u) M u :=
      matMul_congr_left Y M N u hSpan
    have hSZ : Γ ⊢[PRAAx] matEq (matMul T Z M N c) (matMul (matMul S R M N N) Z M N c) M c :=
      matMul_congr_left Z M N c hSpan
    exact matEq_trans (matEq_vcatMat
      (matEq_hcatMat (scaleMat_congr_matEq (rationalEq_refl s) hSY) hSZ)
      (matEq_refl (identityMat N) N N)) q1
  have hMN_le := ipra_add_le_add_right (c := N) hNM
  have h12 := rowLatticeVal_antitone p Jk_R Jk E1 (N + N) (M + N) N hp
    (ipra_le_add_right N N) (le_trans (ipra_le_add_right N N) hMN_le) hE1Int hE1J hrankJkR
  have h21 := rowLatticeVal_antitone p Jk Jk_R E2 (M + N) (N + N) N hp
    (le_trans (ipra_le_add_right N N) hMN_le) (ipra_le_add_right N N) hE2Int hE2JR h12.andE₁
  refine .andI h12.andE₁ (ZT.derive ?_)
  have ej := ZT.toZ_eq (zle_antisymm h12.andE₂ h21.andE₂)
  have ejr := ZT.toZ_eq hJkReq
  dsimp only [filteredStackGain, filteredRowCost]
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_mul] at ej ejr ⊢
  linear_combination ej + ejr

theorem fixedGainStackMat_eq_quotient_of_ge_diag (p T Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hrankDY : Γ ⊢[PRAAx] hasFullColRank p
      (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u)
    (hge : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      zle (value (Syn.shift p) (cell (Syn.shift (ratSmithS p
        (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u)) (var 0) (var 0)))
        ⟨Syn.shift k.pos, Syn.shift k.neg⟩)) :
    let N := u + c
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat u * k + rowLatticeVal p (fixedGainStackMat p T Y Z M u c k) (M + N) N -
        rowLatticeVal p T M N)
      (rowLatticeVal p (quotientStackMat T Y Z M u c) (M + c) N - rowLatticeVal p T M N) := by
  intro N
  have hJk := fixedGainStackMat_val_eq p T Y Z M u c k hp hNM
  have hStab := filteredStackGain_eq_stabilized_of_ge_diag p T Y Z M u c k hp hrankDY hge
  have hJ := quotientStackMat_val_eq p T Y Z M u c hp hNM hrankT hrankDY
  exact zt_eq_trans hJk.andE₂ (zt_eq_trans hStab (zt_eq_symm hJ.andE₂))

theorem fixedGainStackMat_stabilized_ceiling (p T Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hrankDY : Γ ⊢[PRAAx] hasFullColRank p
      (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u) :
    let N := u + c
    Γ ⊢[PRAAx] zle
      (ZT.ofNat u * k + rowLatticeVal p (fixedGainStackMat p T Y Z M u c k) (M + N) N -
        rowLatticeVal p T M N)
      (rowLatticeVal p (quotientStackMat T Y Z M u c) (M + c) N - rowLatticeVal p T M N) := by
  intro N
  have hJk := fixedGainStackMat_val_eq p T Y Z M u c k hp hNM
  have hLe := filteredStackGain_le_stabilized p T Y Z M u c k hp hrankDY
  have hJ := quotientStackMat_val_eq p T Y Z M u c hp hNM hrankT hrankDY
  exact zle_congr (zt_eq_symm hJk.andE₂) (zt_eq_symm hJ.andE₂) hLe

#print axioms integralRect_subMat
#print axioms matEq_subMat
#print axioms matEq_subMat_vcat_top
#print axioms matEq_subMat_vcat_bot
#print axioms matEq_subMat_hcat_left
#print axioms matEq_subMat_hcat_right
#print axioms matEq_vcat_subMat
#print axioms matEq_hcat_subMat
#print axioms matMul_subMat_rows
#print axioms matMul_subMat_cols
#print axioms matEq_blockLowerTri_of_subMat_zero
#print axioms matEq_blockUpperTri_of_subMat_zero
#print axioms matEq_identityMat_blockDiag
#print axioms matEq_eq_matNeg_of_matAdd_zero
#print axioms matMul_left_inv_right
#print axioms ratSmithL_mul_bot_zero
#print axioms matMul_shiftPerm_swap_top
#print axioms matMul_shiftPerm_swap_bot
#print axioms matEq_shiftPerm_vcat
#print axioms rowLatticeVal_vcat_swap
#print axioms rowLatticeVal_vcat_id_top
#print axioms rowLatticeVal_vcat_id_bot
#print axioms auxClearCost_eq_neg_rowLatticeVal
#print axioms optCarryCost_eq_neg_rowLatticeVal
#print axioms subst_optCarryGain
#print axioms optCarryGain_le_rowLatticeVal
#print axioms optCarryGain_eq_rowLatticeVal_of_scaled_inv_integral
#print axioms scaled_rowBasis_inv_integral_of_ge_diag
#print axioms optCarryGain_eq_rowLatticeVal_of_ge_diag
#print axioms subst_stabilizeExp
#print axioms optCarryGain_stabilizes_at_exp
#print axioms filteredStackGain_le_stabilized
#print axioms filteredStackGain_eq_stabilized_of_ge_diag
#print axioms filteredStackGain_stabilizes_at_exp
#print axioms rowLatticeVal_rowBasis_mul_eq
#print axioms raw_stack_defect_eq
#print axioms filtered_stack_defect_eq
#print axioms filtered_defect_le_raw_defect
#print axioms filtered_defect_antitone
#print axioms subst_fixedGainStackMat
#print axioms quotientStackMat_val_eq
#print axioms fixedGainStackMat_val_eq
#print axioms fixedGainStackMat_eq_quotient_of_ge_diag
#print axioms fixedGainStackMat_stabilized_ceiling

end LeanProofs.IPRA.Analysis.RationalLocalDefect


