import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Core.Chain
import IPRADerivations.Core.IntegerBounds
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.LogicTactics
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
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantValuation

/-!
# `p`-Local Optimal Carry Stabilization, Exact Lattice Defect, and Quotient Stacks

General `p`-local linear algebra theorems (outside `GRH/`) completing the row/carry
duality and defect analysis of `rh_price.tex` §§3.3.2–3.3.4:

- **Section 1 (Smith zero tails and identity-augmented lattice duality)** uses the
  slicing and row-swap lemmas of `RationalMatrixSlices` to prove
  `matMul_left_inv_right`, `ratSmithL_mul_bot_zero`,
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
open RationalDeterminantValuation (det_val_mul_right det_val_split_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply multiply_guard)
open RationalDivision
  (reciprocal subst_reciprocal multiply_zero_right rationalEq_of_eq rationalEq_refl rationalEq_symm
   rationalEq_trans)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalMatrixAlgebra
  (matMul_replace_left matMul_replace_right condVal_zero identityMat subst_identityMat diagMat_diag
   diagMat_off unimodular unimodular_det_unit wellFormedRect_matMul integralRect integralRect_intro
   integralRect_congr_matEq integralRect_matMul integralRect_identityMat integralMatrix_of_integralRect
   subst_integralRect integral_congr integral_zero matEq matEq_refl matEq_symm matEq_trans matEq_of_eq
   subst_matEq matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left
   matMul_id_right subst_matMul determinant_congr_matEq determinant_identityMat subst_succ_eq_shift)
open RationalBlockPartitions (product_row_upper product_row_id extendRows integralRect_extendRows extendRows_vcat)
open RationalBlockMatrices
  (subMat subst_subMat hcatMat subst_hcatMat integralRect_hcatMat vcatMat subst_vcatMat integralRect_vcatMat
   subst_blockDiagMat subst_shiftPermIdx shiftPermMat subst_shiftPermMat)
open RationalPrimeValuation (nonzero nonzero_mul_iff subst_nonzero value subst_value ratio subst_ratio
  value_ratio congr_value value_multiply)
open RationalPrimeValuationOrder
  (value_one value_reciprocal zle_refl zle_trans zle_congr zle_add zle_neg zle_antisymm
   nonzero_of_rationalEq)
open RationalLocalSmith (isDiagMat)
open RationalLocalInversion
  (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_scaleMat
   integralRect_scaleMat wellFormedRect_scaleMat diagInvVec subst_diagInvVec diagInvVec_at diagInvMat
   subst_diagInvMat matMul_diag_diagInv_right ratSmithL ratSmithLinv ratSmithR ratSmithRinv ratSmithS
   subst_ratSmithL subst_ratSmithLinv subst_ratSmithR subst_ratSmithRinv subst_ratSmithS
   rat_local_smith_unimodular_left rat_local_smith_unimodular_right rat_local_smith_factorization
   rat_local_smith_off_diag_zero ratSmithInv subst_ratSmithInv ratSmithInv_mul_right ratSmithInv_mul_left)
open RationalLocalClearing
  (clearCost subst_clearCost colClearMat rowClearMat subst_rowClearMat colClearMat_integral
   colClearMat_det_val colClearMat_clears colClearMat_optimal rowClearMat_integral)
open RationalLocalLattice
  (subMat_zero_at matMul_hcat_right rowEmbedTop rowEmbedTop_integral matMul_rowEmbedTop_vcat
   determinant_scaleMat_ratio_val rowBasisCoord subst_rowBasisCoord rowBasisSpan subst_rowBasisSpan rowBasis
   subst_rowBasis rowLatticeVal subst_rowLatticeVal hasFullColRank subst_hasFullColRank
   rowBasisCoord_integral rowBasisSpan_integral rowBasis_eq_topSmith_Rinv rowBasis_span_eq rowBasis_det_val
   fullColRank_of_witness rowLatticeVal_le_of_integral_comb rowLatticeVal_antitone auxClearCost
   subst_auxClearCost filteredRowCost subst_filteredRowCost filteredRowBasisCoord
   subst_filteredRowBasisCoord filteredRowBasis subst_filteredRowBasis auxClearCost_eq_clearCost_TZ
   filteredRowBasisCoord_integral filteredRowBasis_eq_coord_T filteredRowBasis_clears_aux
   filteredRowBasis_det_val filteredRowBasis_universal_factor filteredRowCost_antitone)
open RationalLocalOptimalCarry
  (ratSmithInv_det_val optCarryMat subst_optCarryMat optCarryCost subst_optCarryCost filteredCarryCost
   subst_filteredCarryCost filteredStackGain subst_filteredStackGain optCarryMat_integral
   optCarryMat_det_val optCarryMat_clears optCarryCost_optimal filteredStackGain_monotone)
open RationalBlockTriangular
  (zeroMat subst_zeroMat integralRect_zeroMat matNeg subst_matNeg integralRect_matNeg matAdd subst_matAdd
   matAdd_zero_right matAdd_neg_cancel matEq_hcatMat matEq_vcatMat matMul_zero_left matMul_vcat_left
   blockLowerTri blockUpperTri determinant_blockLowerTri determinant_blockUpperTri
   integralRect_shiftPermMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1. Smith zero tails and identity-augmented lattice duality -/

theorem matMul_left_inv_right (p S B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hSB : Γ ⊢[PRAAx] matEq (matMul S B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul B S m m m) (identityMat m) m m := by
  have h := ratSmithInv_mul_right p B m hp hdet
  exact matEq_trans (matMul_congr_right B m m m
    (RationalMatrixDistributivity.matInv_unique B S _ m hSB h)) h

theorem ratSmithL_mul_bot_zero (p X N1 N2 : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (subMat (matMul (ratSmithL p X (N1 + N2) N1) X (N1 + N2) (N1 + N2) N1)
      N1 zero N2 N1) (zeroMat N2 N1) N2 N1 := by
  let M := N1 + N2
  let L := ratSmithL p X M N1
  let S := ratSmithS p X M N1
  let Rinv := ratSmithRinv p X M N1
  have hLX : Γ ⊢[PRAAx] matEq (matMul L X M M N1) (matMul S Rinv M N1 N1) M N1 := by
    dsimp only [L, S, Rinv]
    ipra_mat_mul [rat_local_smith_factorization p X M N1 hp,
      (rat_local_smith_unimodular_right p X M N1 hp).andE₂.andE₂.andE₁]
  have hSbot := matEq_bot_of_zeroRowsFrom (RationalLocalLattice.zeroRowsFrom_ratSmithS p X (N1 + N2) N1 hp)
  exact ipra_chain matEq_trans [
    matEq_subMat (le_refl (N1 + N2)) (le_congr (zero_add N1).eqSymm (.eqRefl N1) (le_refl N1)) hLX,
    matEq_symm (matMul_subMat_rows S Rinv N1 N2 M N1 N1 (le_refl (N1 + N2))),
    matMul_congr_left Rinv N2 N1 N1 hSbot, matMul_zero_left N2 N1 N1 Rinv]

private theorem matMul_hcat_vcat_id_right (C1 C2L C2R A1 A2 P N u c : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (hcatMat C1 (hcatMat C2L C2R P u c) P N (u + c))
        (vcatMat (hcatMat A1 A2 N u c) (identityMat (u + c)) N (u + c) (u + c))
        P (N + (u + c)) (u + c))
      (hcatMat (matAdd (matMul C1 A1 P N u) C2L P u)
        (matAdd (matMul C1 A2 P N c) C2R P c) P u c)
      P (u + c) := by
  exact ipra_chain matEq_trans [
    product_row_id C1 (hcatMat C2L C2R P u c) (hcatMat A1 A2 N u c) P N (u + c),
    RationalBlockTriangular.matAdd_congr_matEq (matMul_hcat_right C1 A1 A2 P N u c) (matEq_refl _ P (u + c)),
    matEq_matAdd_hcat (matMul C1 A1 P N u) (matMul C1 A2 P N c) C2L C2R P u c]

private theorem isDiagMat_subMat_ratSmithS (p A M u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (huM : Γ ⊢[PRAAx] le u M) :
    Γ ⊢[PRAAx] isDiagMat (subMat (ratSmithS p A M u) zero zero u u) u := by
  unfold isDiagMat
  ipra_enter [hi, hj, hne] with [hp, huM] using [subst_prime, subst_subMat, subst_ratSmithS,
    subst_cell, subst_rationalEq, subst_scalarZero, Fin.succ_zero_eq_one]
  refine rationalEq_trans (rationalEq_of_eq (subMat_zero_at _ _ _ _ _ hi hj)) ?_
  exact rat_local_smith_off_diag_zero _ _ _ _ _ _ hp (lt_of_lt_of_le hi huM) hj hne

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
  exact zle_congr (ZT.eq_refl _) hz (zle_refl (ZT.ofNat zero))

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
  have hEint : Γ ⊢[PRAAx] integralRect p E (M1 + M2) (M2 + M1) :=
    RationalMatrixAlgebra.integralRect_congr (.eqRefl p) (.eqRefl E) (add_comm M2 M1)
      (.eqRefl _) (integralRect_shiftPermMat p M2 M1 hp)
  have hDimEq : Γ ⊢[PRAAx] matMul E (vcatMat B A M2 M1 N) (M2 + M1) (M2 + M1) N ≐
      matMul E (vcatMat B A M2 M1 N) (M1 + M2) (M2 + M1) N :=
    matMul_congr (.eqRefl E) (.eqRefl _) (add_comm M2 M1) (.eqRefl _) (.eqRefl _)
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
  have hN2 : Γ ⊢[PRAAx] le N (M2 + M1) := le_congr (.eqRefl N) (add_comm M1 M2) hN1
  have h1 := rowLatticeVal_vcat_swap_half p A B M1 M2 N hp hN1 hN2 hrank
  have h2 := rowLatticeVal_vcat_swap_half p B A M2 M1 N hp hN2 hN1 h1.andE₁
  exact .andI h1.andE₁ (zle_antisymm h2.andE₂ h1.andE₂)

theorem rowLatticeVal_vcat_id_top (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat (identityMat N) A N M N) (N + M) N ⋏
      ZT.eq (rowLatticeVal p (vcatMat (identityMat N) A N M N) (N + M) N)
        (-(ZT.ofNat (clearCost p A M N))) := by
  let V := vcatMat (identityMat N) A N M N
  have hNM : Γ ⊢[PRAAx] le N (N + M) := le_add_right N M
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
      (le_congr (zero_add N).eqSymm (.eqRefl _) hNM)
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N)) hSInt
  have hS2Int : Γ ⊢[PRAAx] integralRect p S2 M N :=
    integralRect_subMat p S N zero M N (N + M) N
      (le_refl (N + M)) (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N)) hSInt
  have hS1B_eq : Γ ⊢[PRAAx] matEq (matMul S1 B N N N) (identityMat N) N N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_subMat_rows S B zero N (N + M) N N
      (le_congr (zero_add N).eqSymm (.eqRefl _) hNM)
    have p2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (zero_add N).eqSymm (.eqRefl _) hNM)
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N))
      (matEq_symm hSpan)
    have p3 : Γ ⊢[PRAAx] _ := matEq_subMat_vcat_top (identityMat N) A N M N
    exact matEq_trans p1 (matEq_trans p2 p3)
  have hv1 := value_one p hp
  have hc1 := congr_value p (determinant (identityMat N) N) scalarOne hp hv1.andE₁
    (determinant_identityMat N)
  have hSplit := det_val_split_mul hp (matEq_symm hS1B_eq) hc1.andE₁
  have hnzS1 := hSplit.andE₁
  have hS1Val : Γ ⊢[PRAAx] ZT.eq (value p (determinant S1 N)) (-(rowLatticeVal p V (N + M) N)) := by
    ipra_zlc -hSplit.andE₂.andE₂ + hc1.andE₂ + hv1.andE₂ - hBdet.andE₂
  have hBS1_eq := matMul_left_inv_right p S1 B N hp hBdet.andE₁ hS1B_eq
  have hAS1_eq : Γ ⊢[PRAAx] matEq (matMul A S1 M N N) S2 M N := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matEq_subMat_vcat_bot (identityMat N) A N M N)
    have q2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_refl (N + M))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N)) hSpan
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_rows S B N M (N + M) N N (le_refl (N + M)))
    have hA_eq : Γ ⊢[PRAAx] matEq A (matMul S2 B M N N) M N := matEq_trans q1 (matEq_trans q2 q3)
    exact matEq_trans (matMul_congr_left S1 M N N hA_eq)
      (RationalMatrixAlgebra.matMul_inverse_pair_right S2 M hBS1_eq)
  have hAS1_int : Γ ⊢[PRAAx] integralRect p (matMul A S1 M N N) M N :=
    integralRect_congr_matEq p _ _ M N hp (wellFormedRect_matMul A S1 M N N) hAS1_eq hS2Int
  have hOpt := colClearMat_optimal p A S1 M N hp hS1Int hnzS1 hAS1_int
  have hUpper : Γ ⊢[PRAAx] zle (rowLatticeVal p V (N + M) N) (-(ZT.ofNat (clearCost p A M N))) :=
    zle_congr (by ipra_zlc -hS1Val) (ZT.eq_refl _) (zle_neg hOpt)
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
    · ipra_zlc hBU0_val.andE₂ + hBdet.andE₂ + hU0Det.andE₂
  exact .andI hrank (zle_antisymm hUpper hLower)

theorem rowLatticeVal_vcat_id_bot (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat A (identityMat N) M N N) (M + N) N ⋏
      ZT.eq (rowLatticeVal p (vcatMat A (identityMat N) M N N) (M + N) N)
        (-(ZT.ofNat (clearCost p A M N))) := by
  have htop := rowLatticeVal_vcat_id_top p A M N hp
  have hswap := rowLatticeVal_vcat_swap p (identityMat N) A N M N hp (le_add_right N M) htop.andE₁
  exact .andI hswap.andE₁ (ZT.eq_trans (ZT.eq_symm hswap.andE₂) htop.andE₂)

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
      ipra_chain matEq_trans [q1, q2, q3, q4]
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
    exact ipra_chain matEq_trans [p1, p2, p3, p4, p5]
  have hBinv_eq : Γ ⊢[PRAAx] matEq Binv Binv' u u := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right Binv u u)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right Binv u u u (matEq_symm hBBinv'_eq)
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Binv B Binv' u u u u)
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_left Binv' u u u (ratSmithInv_mul_left p B u hp hBdet.andE₁)
    have q5 : Γ ⊢[PRAAx] _ := matMul_id_left Binv' u u
    exact ipra_chain matEq_trans [q1, q2, q3, q4, q5]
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
              Function.comp_apply, Fm.subst_all, Fm.subst_imp, subst_lt, ZT.subst_zle,
              subst_value, subst_cell, subst_ratSmithS, ZT.subst_mk, Syn.subst_var,
              Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
              hge.shift.shift.wk.wk.wk
          have hInst : Δe ⊢[PRAAx] lt (var 1) u₂ ⟶
              zle (value p₂ (cell S₂ (var 1) (var 1))) k₂ := by
            simpa only [Fm.subst_imp, subst_lt, ZT.subst_zle, subst_value, subst_cell,
              ZT.subst_mk, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hgeSh.allE (var 1)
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
    rw [ZT.subst_zle, subst_stabilizeExp] at h0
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
    (le_add_right u c) hrankDY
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
    (u + c) u k hp (le_add_right u c) hrankDY hge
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
    (u + c) u k hp (le_add_right u c) hrankDY hk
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
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c)) hM_hcat
    have q2 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_left_gen (matMul L RY N N u) (matMul L RZ N N c)
      u c N u c (le_refl (u + c))
    have q3 : Γ ⊢[PRAAx] _ := ratSmithL_mul_bot_zero p RY u c hp
    exact matEq_trans q1 (matEq_trans q2 q3)
  have hM_tri := matEq_trans hM_hcat (matEq_trans (matEq_symm hM_hcat)
    (matEq_blockUpperTri_of_subMat_zero M u c hM_tr_zero))
  have hM_tl : Γ ⊢[PRAAx] matEq (subMat M zero zero u u) (rowBasis p RY N u) u u := by
    have t1 : Γ ⊢[PRAAx] _ := matEq_subMat (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c))
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c)) hM_hcat
    have t2 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_left_gen (matMul L RY N N u) (matMul L RZ N N c)
      zero u N u c (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c))
    have t3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_rows L RY zero u N N u
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c)))
    exact matEq_trans t1 (matEq_trans t2 t3)
  have hM_br : Γ ⊢[PRAAx] matEq (subMat M u u c c) (matMul K Z c N c) c c := by
    have b1 : Γ ⊢[PRAAx] _ := matEq_subMat (le_refl (u + c)) (le_refl (u + c)) hM_hcat
    have b2 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_right_gen (matMul L RY N N u) (matMul L RZ N N c)
      u c N u c (le_refl (u + c))
    have b3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_rows L RZ u c N N c (le_refl (u + c)))
    have b4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (subMat L u zero c N) R Z c N N c)
    exact ipra_chain matEq_trans [b1, b2, b3, b4]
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
  ipra_rcases (nonzero_mul_iff _ _).iffMp hnzProd as ⟨hRBnz, hKZnz⟩
  have hrankRY : Γ ⊢[PRAAx] hasFullColRank p RY N u :=
    fullColRank_of_witness p RY (rowBasisCoord p RY N u) N u hp (le_add_right u c)
      (rowBasisCoord_integral p RY N u hp (le_add_right u c)) hRBnz
  have hRYdet := rowBasis_det_val p RY N u hp (le_add_right u c) hrankRY
  have hvm := value_multiply p (determinant (rowBasis p RY N u) u) (determinant (matMul K Z c N c) c)
    hp hRYdet.andE₁ hKZnz
  have hvc := congr_value p (determinant M N) _ hp hvm.andE₁ hdetSplitEq
  refine .andI hrankRY (.andI hKZnz ?_)
  ipra_zlc -hM_val.andE₂ - hLdet.andE₂ - hRB_val.andE₂ + hvc.andE₂ + hvm.andE₂ + hRYdet.andE₂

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
  have hMulEq := rowLatticeVal_rowBasis_mul_eq p T Y M N u hp hNM (le_add_right u c) hSq.andE₁
  have hAux := auxClearCost_eq_neg_rowLatticeVal p T Z M N c hp hNM
  have hAuxDet := rowBasis_det_val p (vcatMat (identityMat c) (matMul T Z M N c) c M c)
    (c + M) c hp (le_add_right c M) hAux.andE₁
  refine .andI hMulEq.andE₁ (.andI hSq.andE₂.andE₁ (.andI hAuxDet.andE₁ ?_))
  ipra_zlc [filteredRowCost, rawKernelMat, auxSpanBasis, N, R]
      hSq.andE₂.andE₂ - hRdet.andE₂ + hMulEq.andE₂ + hAuxDet.andE₂ + hAux.andE₂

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
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N))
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
  refine .andI hSq.andE₁ (.andI hSq.andE₂.andE₁ (.andI hKZ_nonneg ?_))
  ipra_zlc [filteredKernelMat, N, D] hSq.andE₂.andE₂ - hDdet.andE₂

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
    (le_add_right u c) (le_trans (le_add_right u c) hNM)
    (filteredRowBasisCoord_integral p T Z M N c hp hNM)
    (matEq_trans (matMul_congr_left Y N N u (filteredRowBasis_eq_coord_T p T Z M N c))
      (matMul_assoc Cf T Y N M N u))
    hFilt.andE₁
  let c0 := value p (determinant (hcatMat Y Z N u c) N) + filteredRowCost p T Z M N c
  refine zle_congr ?_ ?_ (zle_add (zle_refl c0) (zle_neg hAnti.andE₂))
  · ipra_zlc [c0] hFilt.andE₂.andE₂.andE₂
  · ipra_zlc [c0] hRaw.andE₂.andE₂.andE₂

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
  · ipra_zlc hFilt2.andE₂.andE₂.andE₂
  · ipra_zlc hFilt1.andE₂.andE₂.andE₂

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

private theorem matEq_hcat3_subMat (C P N u c : PTm n) :
    Γ ⊢[PRAAx] matEq C (hcatMat (subMat C zero zero P N)
      (hcatMat (subMat C zero N P u) (subMat C zero (N + u) P c) P u c) P N (u + c))
      P (N + (u + c)) :=
  matEq_trans (matEq_hcat_subMat C P N (u + c))
    (matEq_hcatMat (matEq_refl _ P N) (matEq_subMat_hcat C zero N P u c (.eqRefl (N + u))))

/-- Recover the product with a vertical stack from any horizontal splitting of the row. -/
private theorem matMul_split_vcat_id_bot {C A B N c : PTm n} (Z : PTm n)
    (h : Γ ⊢[PRAAx] matEq C (hcatMat A B c N c) c (N + c)) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul A Z c N c) B c c)
      (matMul C (vcatMat Z (identityMat c) N c c) c (N + c) c) c c :=
  matEq_symm (matEq_trans (matMul_congr_left (vcatMat Z (identityMat c) N c c) c (N + c) c h)
    (product_row_id A B Z c N c))

/-- A common bottom block can be kept fixed when passing to the row basis of
`T` in the top block `T X`. The top blocks `A` and `D` may be supplied in
expanded form. Full column rank of the smaller stack suffices. -/
theorem rowLatticeVal_vcat_rowBasis {p M N K A D : PTm n} (T X B c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M) (hK : Γ ⊢[PRAAx] le K (N + c))
    (hA : Γ ⊢[PRAAx] matEq (matMul T X M N K) A M K)
    (hD : Γ ⊢[PRAAx] matEq (matMul (rowBasis p T M N) X N N K) D N K)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p (vcatMat D B N c K) (N + c) K) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat A B M c K) (M + c) K ⋏
      ZT.eq (rowLatticeVal p (vcatMat A B M c K) (M + c) K)
        (rowLatticeVal p (vcatMat D B N c K) (N + c) K) := by
  let C := rowBasisCoord p T M N
  let S := rowBasisSpan p T M N
  have forward : Γ ⊢[PRAAx] matEq (matMul C A N M K) D N K :=
    ipra_chain matEq_trans [matMul_congr_right C N M K (matEq_symm hA),
      matEq_symm (matMul_assoc C T X N M N K), hD]
  have back : Γ ⊢[PRAAx] matEq (matMul S D M N K) A M K :=
    ipra_chain matEq_trans [matMul_congr_right S M N K (matEq_symm hD),
      matMul_replace_left X K (matEq_symm (rowBasis_span_eq p T M N hp hNM)), hA]
  have hK' := le_trans hK (add_le_add_right c hNM)
  have h₁ := rowLatticeVal_antitone p (vcatMat D B N c K) (vcatMat A B M c K)
    (extendRows C N M c) (N + c) (M + c) K hp hK hK'
    (integralRect_extendRows c hp (rowBasisCoord_integral p T M N hp hNM))
    (matEq_symm (extendRows_vcat B c forward)) hrank
  have h₂ := rowLatticeVal_antitone p (vcatMat A B M c K) (vcatMat D B N c K)
    (extendRows S M N c) (M + c) (N + c) K hp hK' hK
    (integralRect_extendRows c hp (rowBasisSpan_integral p T M N hp hNM))
    (matEq_symm (extendRows_vcat B c back)) h₁.andE₁
  exact .andI h₁.andE₁ (zle_antisymm h₁.andE₂ h₂.andE₂)

/-- Transport the size of a unimodular pair without changing the codes of either matrix. -/
theorem unimodular_congr_size {p A B m k : PTm n} (h : Γ ⊢[PRAAx] m ≐ k)
    (u : Γ ⊢[PRAAx] unimodular p A B m) : Γ ⊢[PRAAx] unimodular p A B k := by
  ipra_rw [h] at u using [RationalMatrixAlgebra.subst_unimodular]
  exact u

/-- The row permutation after Smith reduction is itself a unimodular change of rows. -/
theorem unimodular_shiftPerm_ratSmithL (p A u c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let m := c + u
    Γ ⊢[PRAAx] unimodular p
      (matMul (shiftPermMat c u) (ratSmithL p A m c) m m m)
      (matMul (ratSmithLinv p A m c) (RationalBlockMatrices.shiftPermInvMat c u) m m m) (u + c) := by
  intro m
  exact unimodular_congr_size (add_comm c u)
    (RationalMatrixAlgebra.unimodular_comp p _ _ _ _ m hp
      (RationalBlockTriangular.shiftPermMat_unimodular p c u hp)
      (rat_local_smith_unimodular_left p A m c hp))

private theorem matEq_shiftPerm_ratSmithL_tr_zero (p BJ u c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let N := u + c
    let BJR := subMat BJ zero u N c
    let LJ := ratSmithL p BJR (c + u) c
    let P := matMul (shiftPermMat c u) LJ (c + u) (c + u) (c + u)
    let MJ := matMul P BJ N N N
    Γ ⊢[PRAAx] matEq (subMat MJ zero u u c) (zeroMat u c) u c := by
  intro N BJR LJ P MJ
  have h0uN : Γ ⊢[PRAAx] le (zero + u) N :=
    le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c)
  have h0uCu : Γ ⊢[PRAAx] le (zero + u) (c + u) :=
    le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_left u c)
  have h0cc : Γ ⊢[PRAAx] le (zero + c) c :=
    le_congr (zero_add c).eqSymm (.eqRefl _) (le_refl c)
  have s0a : Γ ⊢[PRAAx] _ := matEq_of_eq (M := u) (N := c) (subMat_congr_args (.eqRefl MJ)
    (add_zero zero).eqSymm (add_zero u).eqSymm (.eqRefl u) (.eqRefl c))
  have s0b : Γ ⊢[PRAAx] _ := matEq_symm (matEq_nested_subMat MJ zero u N c zero zero u c h0uN h0cc)
  have s1 : Γ ⊢[PRAAx] _ := matEq_subMat h0uN h0cc
    (matEq_symm (matMul_subMat_cols P BJ N N u c N (le_refl N)))
  have hDimP : Γ ⊢[PRAAx] matMul P BJR N N c ≐ matMul P BJR (c + u) (c + u) c :=
    matMul_congr (.eqRefl P) (.eqRefl BJR) (add_comm u c) (add_comm u c) (.eqRefl c)
  have s3 : Γ ⊢[PRAAx] _ := matEq_subMat h0uCu h0cc
    (matEq_trans (matEq_of_eq hDimP)
      (matMul_assoc (shiftPermMat c u) LJ BJR (c + u) (c + u) (c + u) c))
  have s4 : Γ ⊢[PRAAx] _ := matMul_shiftPerm_swap_top (matMul LJ BJR (c + u) (c + u) c) c u c
  have s5 : Γ ⊢[PRAAx] _ := ratSmithL_mul_bot_zero p BJR c u hp
  exact ipra_chain matEq_trans [s0a, s0b, s1, s3, s4, s5]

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
  have hCInt := rowBasisCoord_integral p T M N hp hNM
  have hVZ := rowLatticeVal_vcat_id_bot p RZ N c hp
  have hWInt := rowClearMat_integral p RZ N c hp
  have hDYdet := rowBasis_det_val p DY N u hp (le_add_right u c) hrankDY
  have hVZdet := rowBasis_det_val p VZ (N + c) c hp (le_add_left c N) hVZ.andE₁
  -- Step 2: upper bound on J_R via C_up
  let KY := rowBasisCoord p DY N u
  let C1 := matMul KY Wclr u N N
  let C2 := matNeg (matMul KY DZ u N c) u c
  let Ctop := hcatMat C1 C2 u N c
  let Cbot := rowBasisCoord p VZ (N + c) c
  let Cup := vcatMat Ctop Cbot u c (N + c)
  have hKYInt := rowBasisCoord_integral p DY N u hp (le_add_right u c)
  have hDZInt := filteredRowBasis_clears_aux p T Z M N c hp
  have hC1Int : Γ ⊢[PRAAx] integralRect p C1 u N := integralRect_matMul p KY Wclr u N N hp hKYInt hWInt
  have hC2Int : Γ ⊢[PRAAx] integralRect p C2 u c :=
    integralRect_matNeg p (matMul KY DZ u N c) u c hp
      (integralRect_matMul p KY DZ u N c hp hKYInt hDZInt)
  have hCbotInt := rowBasisCoord_integral p VZ (N + c) c hp (le_add_left c N)
  have hCupInt : Γ ⊢[PRAAx] integralRect p Cup N (N + c) :=
    integralRect_vcatMat p Ctop Cbot u c (N + c)
      (integralRect_hcatMat p C1 C2 u N c hC1Int hC2Int) hCbotInt
  have hC1RY : Γ ⊢[PRAAx] matEq (matMul C1 RY u N u) (rowBasis p DY N u) u u :=
    matMul_replace_right KY u (matEq_symm (matMul_assoc Wclr R Y N N N u))
  have hC1RZ : Γ ⊢[PRAAx] matEq (matMul C1 RZ u N c) (matMul KY DZ u N c) u c :=
    matMul_replace_right KY u (matEq_symm (matMul_assoc Wclr R Z N N N c))
  have hCtop_JR : Γ ⊢[PRAAx] matEq (matMul Ctop J_R u (N + c) N)
      (hcatMat (rowBasis p DY N u) (zeroMat u c) u u c) u N := by
    exact matEq_trans (product_row_upper C1 C2 RY RZ u N u c)
      (matEq_hcatMat hC1RY (matEq_trans (RationalBlockTriangular.matAdd_congr_matEq hC1RZ (matEq_refl C2 u c))
        (matAdd_neg_cancel (matMul KY DZ u N c) u c)))
  let Cb1 := subMat Cbot zero zero c N
  let Cb2 := subMat Cbot zero N c c
  let Abl := matMul Cb1 RY c N u
  have hCbot_split : Γ ⊢[PRAAx] matEq Cbot (hcatMat Cb1 Cb2 c N c) c (N + c) :=
    matEq_hcat_subMat Cbot c N c
  have hCbot_JR : Γ ⊢[PRAAx] matEq (matMul Cbot J_R c (N + c) N)
      (hcatMat Abl (rowBasis p VZ (N + c) c) c u c) c N := by
    exact ipra_chain matEq_trans [matMul_congr_left J_R c (N + c) N hCbot_split,
      product_row_upper Cb1 Cb2 RY RZ c N u c,
      matEq_hcatMat (matEq_refl Abl c u) (matMul_split_vcat_id_bot RZ hCbot_split)]
  have hCup_tri : Γ ⊢[PRAAx] matEq (matMul Cup J_R N (N + c) N)
      (blockLowerTri (rowBasis p DY N u) Abl (rowBasis p VZ (N + c) c) u c) N N :=
    matEq_trans (matMul_vcat_left Ctop Cbot J_R u c (N + c) N)
      (matEq_vcatMat hCtop_JR hCbot_JR)
  have hCup_detEq := rationalEq_trans (determinant_congr_matEq _ _ N hCup_tri)
    (determinant_blockLowerTri (rowBasis p DY N u) Abl (rowBasis p VZ (N + c) c) u c)
  have hCup_vm := value_multiply p (determinant (rowBasis p DY N u) u)
    (determinant (rowBasis p VZ (N + c) c) c) hp hDYdet.andE₁ hVZdet.andE₁
  have hCup_det := congr_value p (determinant (matMul Cup J_R N (N + c) N) N) _
    hp hCup_vm.andE₁ hCup_detEq
  have hUpperJR := rowLatticeVal_le_of_integral_comb p J_R Cup (N + c) N hp
    (le_add_right N c) hCupInt hCup_det.andE₁
  have hrankJR := hUpperJR.andE₁
  have hJR_le : Γ ⊢[PRAAx] zle (rowLatticeVal p J_R (N + c) N)
      (rowLatticeVal p DY N u - ZT.ofNat (auxClearCost p T Z M N c)) := by
    refine zle_congr (ZT.eq_refl _) ?_ hUpperJR.andE₂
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
  have hBJdet := rowBasis_det_val p J_R (N + c) N hp (le_add_right N c) hrankJR
  have hCJInt := rowBasisCoord_integral p J_R (N + c) N hp (le_add_right N c)
  have hP := unimodular_shiftPerm_ratSmithL p BJR u c hp
  have hPval := unimodular_det_unit p P _ N hp hP
  have hMJ_val := det_val_mul_right hp hPval.andE₁ hBJdet.andE₁
  have hCMInt : Γ ⊢[PRAAx] integralRect p CM N (N + c) :=
    integralRect_matMul p P CJ N N (N + c) hp hP.andE₁ hCJInt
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
  ipra_rcases (nonzero_mul_iff _ _).iffMp hMJ_nz as ⟨hAtlnz, hAbrnz⟩
  have hMJ_vm := value_multiply p _ _ hp hAtlnz hAbrnz
  have hMJ_vc := congr_value p (determinant MJ N) _ hp hMJ_vm.andE₁ hMJ_detEq
  -- Split CM rows into CMt (u × (N + c)) and CMb (c × (N + c))
  let CMt := subMat CM zero zero u (N + c)
  let CMb := subMat CM u zero c (N + c)
  let Q1t := subMat CMt zero zero u N
  let Q2t := subMat CMt zero N u c
  have hCMtInt : Γ ⊢[PRAAx] integralRect p CMt u (N + c) :=
    integralRect_subMat p CM zero zero u (N + c) N (N + c)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c))
      (le_congr (zero_add (N + c)).eqSymm (.eqRefl _) (le_refl (N + c))) hCMInt
  have hCMbInt : Γ ⊢[PRAAx] integralRect p CMb c (N + c) :=
    integralRect_subMat p CM u zero c (N + c) N (N + c) (le_refl (u + c))
      (le_congr (zero_add (N + c)).eqSymm (.eqRefl _) (le_refl (N + c))) hCMInt
  have hQ1tInt : Γ ⊢[PRAAx] integralRect p Q1t u N :=
    integralRect_subMat p CMt zero zero u N u (N + c)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_add_right N c)) hCMtInt
  have hQ2tInt : Γ ⊢[PRAAx] integralRect p Q2t u c :=
    integralRect_subMat p CMt zero N u c u (N + c)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl u)) (le_refl (N + c)) hCMtInt
  have hCMt_split : Γ ⊢[PRAAx] matEq CMt (hcatMat Q1t Q2t u N c) u (N + c) :=
    matEq_hcat_subMat CMt u N c
  have hCMt_JR : Γ ⊢[PRAAx] matEq (matMul CMt J_R u (N + c) N)
      (hcatMat (matMul Q1t RY u N u) (matAdd (matMul Q1t RZ u N c) Q2t u c) u u c) u N := by
    exact matEq_trans (matMul_congr_left J_R u (N + c) N hCMt_split)
      (product_row_upper Q1t Q2t RY RZ u N u c)
  have hTopRows : Γ ⊢[PRAAx] matEq (subMat MJ zero zero u N) (matMul CMt J_R u (N + c) N) u N :=
    matEq_trans (matEq_subMat (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N)) hMJ_CM)
      (matEq_symm (matMul_subMat_rows CM J_R zero u N (N + c) N
        (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c))))
  have topBlocks := matEq_subMat_of_hcat (matEq_trans hTopRows hCMt_JR)
  have hAtl_eq : Γ ⊢[PRAAx] matEq Atl (matMul Q1t RY u N u) u u := topBlocks.andE₁
  have hQ1tRZQ2_zero : Γ ⊢[PRAAx] matEq (matAdd (matMul Q1t RZ u N c) Q2t u c) (zeroMat u c) u c :=
    matEq_trans (matEq_symm topBlocks.andE₂) hMJ_tr_zero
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
    exact ipra_chain matEq_trans [p1, p2, p3, p4, p5]
  have hFDY_nz : Γ ⊢[PRAAx] nonzero (determinant (matMul F DY u N u) u) :=
    nonzero_of_rationalEq hAtlnz (rationalEq_symm (determinant_congr_matEq Atl _ u hAtl_FDY))
  have hLowAtl := rowLatticeVal_le_of_integral_comb p DY F N u hp (le_add_right u c)
    hFiltFac.andE₁ hFDY_nz
  have hAtl_vc := congr_value p (determinant Atl u) (determinant (matMul F DY u N u) u) hp
    hFDY_nz (determinant_congr_matEq Atl (matMul F DY u N u) u hAtl_FDY)
  -- Bottom c rows of CM multiply VZ to Abr
  have hBotRows : Γ ⊢[PRAAx] matEq (subMat MJ u zero c N) (matMul CMb J_R c (N + c) N) c N :=
    matEq_trans (matEq_subMat (le_refl (u + c))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N)) hMJ_CM)
      (matEq_symm (matMul_subMat_rows CM J_R u c N (N + c) N (le_refl (u + c))))
  let Qb1 := subMat CMb zero zero c N
  let Qb2 := subMat CMb zero N c c
  have hCMb_split : Γ ⊢[PRAAx] matEq CMb (hcatMat Qb1 Qb2 c N c) c (N + c) :=
    matEq_hcat_subMat CMb c N c
  have hCMb_JR : Γ ⊢[PRAAx] matEq (matMul CMb J_R c (N + c) N)
      (hcatMat (matMul Qb1 RY c N u) (matMul CMb VZ c (N + c) c) c u c) c N := by
    exact ipra_chain matEq_trans [matMul_congr_left J_R c (N + c) N hCMb_split,
      product_row_upper Qb1 Qb2 RY RZ c N u c,
      matEq_hcatMat (matEq_refl _ c u) (matMul_split_vcat_id_bot RZ hCMb_split)]
  have hAbr_VZ : Γ ⊢[PRAAx] matEq Abr (matMul CMb VZ c (N + c) c) c c :=
    (matEq_subMat_of_hcat (matEq_trans hBotRows hCMb_JR)).andE₂
  have hCMbVZ_nz : Γ ⊢[PRAAx] nonzero (determinant (matMul CMb VZ c (N + c) c) c) :=
    nonzero_of_rationalEq hAbrnz (rationalEq_symm (determinant_congr_matEq Abr _ c hAbr_VZ))
  have hLowAbr := rowLatticeVal_le_of_integral_comb p VZ CMb (N + c) c hp (le_add_left c N)
    hCMbInt hCMbVZ_nz
  have hAbr_vc := congr_value p (determinant Abr c) (determinant (matMul CMb VZ c (N + c) c) c) hp
    hCMbVZ_nz (determinant_congr_matEq Abr (matMul CMb VZ c (N + c) c) c hAbr_VZ)
  have hJR_ge : Γ ⊢[PRAAx] zle (rowLatticeVal p DY N u - ZT.ofNat (auxClearCost p T Z M N c))
      (rowLatticeVal p J_R (N + c) N) := by
    have hs := zle_add hLowAtl.andE₂ hLowAbr.andE₂
    refine zle_congr ?_ ?_ hs
    · ipra_zlc [auxClearCost] hVZ.andE₂
    · ipra_zlc -hAtl_vc.andE₂ - hAbr_vc.andE₂ - hMJ_vm.andE₂ - hMJ_vc.andE₂ +
          hMJ_val.andE₂ + hPval.andE₂ + hBJdet.andE₂
  have hJReq : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p J_R (N + c) N)
      (rowLatticeVal p DY N u - ZT.ofNat (auxClearCost p T Z M N c)) :=
    zle_antisymm hJR_le hJR_ge
  -- Transfer from the row basis to T with the same bottom block.
  have hTransfer : Γ ⊢[PRAAx] hasFullColRank p J (M + c) N ⋏
      ZT.eq (rowLatticeVal p J (M + c) N) (rowLatticeVal p J_R (N + c) N) :=
    rowLatticeVal_vcat_rowBasis T (hcatMat Y Z N u c)
      (hcatMat (zeroMat c u) (identityMat c) c u c) c hp hNM (le_add_right N c)
      (matMul_hcat_right T Y Z M N u c) (matMul_hcat_right R Y Z N N u c) hrankJR
  refine .andI hTransfer.andE₁ ?_
  ipra_zlc [filteredRowCost] hTransfer.andE₂ + hJReq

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
  have hCInt := rowBasisCoord_integral p T M N hp hNM
  have hWInt := rowClearMat_integral p RZ N c hp
  have hDZInt := filteredRowBasis_clears_aux p T Z M N c hp
  have hTk := optCarryCost_eq_neg_rowLatticeVal p DY N u k hp
  have hVZ := rowLatticeVal_vcat_id_bot p RZ N c hp
  have hTkDet := rowBasis_det_val p TkDY (N + u) u hp (le_add_left u N) hTk.andE₁
  have hVZDet := rowBasis_det_val p VZ (N + c) c hp (le_add_left c N) hVZ.andE₁
  -- Step 2: upper bound on Jk_R via Cup
  let Kk := rowBasisCoord p TkDY (N + u) u
  let Kk1 := subMat Kk zero zero u N
  let Kk2 := subMat Kk zero N u u
  have hKkInt := rowBasisCoord_integral p TkDY (N + u) u hp (le_add_left u N)
  have hKk1Int : Γ ⊢[PRAAx] integralRect p Kk1 u N :=
    integralRect_subMat p Kk zero zero u N u (N + u)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_add_right N u)) hKkInt
  have hKk2Int : Γ ⊢[PRAAx] integralRect p Kk2 u u :=
    integralRect_subMat p Kk zero N u u u (N + u)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl u)) (le_refl (N + u)) hKkInt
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
  have hCbot0Int := rowBasisCoord_integral p VZ (N + c) c hp (le_add_left c N)
  have hCb1Int : Γ ⊢[PRAAx] integralRect p Cb1 c N :=
    integralRect_subMat p Cbot0 zero zero c N c (N + c)
      (le_congr (zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_add_right N c)) hCbot0Int
  have hCb2Int : Γ ⊢[PRAAx] integralRect p Cb2 c c :=
    integralRect_subMat p Cbot0 zero N c c c (N + c)
      (le_congr (zero_add c).eqSymm (.eqRefl _) (le_refl c)) (le_refl (N + c)) hCbot0Int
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
        matMul_replace_right Kk1 u (matEq_trans s1 s2)
      have s4 : Γ ⊢[PRAAx] _ := RationalBlockTriangular.matAdd_congr_matEq s0 (matEq_refl Kk2 u u)
      have s5 : Γ ⊢[PRAAx] _ := matEq_symm (product_row_id Kk1 Kk2 (scaleMat s DY N u) u N u)
      have s6 : Γ ⊢[PRAAx] _ := matMul_congr_left TkDY u (N + u) u (matEq_symm (matEq_hcat_subMat Kk u N u))
      exact matEq_trans s4 (matEq_trans s5 s6)
    have hR1 : Γ ⊢[PRAAx] matEq (matAdd (matMul C1 RZ u N c) C2R u c) (zeroMat u c) u c := by
      have t1 : Γ ⊢[PRAAx] _ := matMul_replace_right Kk1 u (matEq_symm (matMul_assoc Wclr R Z N N N c))
      exact matEq_trans (RationalBlockTriangular.matAdd_congr_matEq t1 (matEq_refl C2R u c))
        (matAdd_neg_cancel (matMul Kk1 DZ u N c) u c)
    exact matEq_trans p1 (matEq_hcatMat hL1 hR1)
  let Abl_k := matMul Cb1 (scaleMat s RY N u) c N u
  have hCbot_Jk : Γ ⊢[PRAAx] matEq (matMul Cbot Jk_R c (N + N) N)
      (hcatMat Abl_k (rowBasis p VZ (N + c) c) c u c) c N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat_id_right Cb1 (zeroMat c u) Cb2 (scaleMat s RY N u) RZ c N u c
    exact matEq_trans q1 (matEq_hcatMat (matAdd_zero_right Abl_k c u)
      (matMul_split_vcat_id_bot RZ (matEq_hcat_subMat Cbot0 c N c)))
  have hCup_tri : Γ ⊢[PRAAx] matEq (matMul Cup Jk_R N (N + N) N)
      (blockLowerTri (rowBasis p TkDY (N + u) u) Abl_k (rowBasis p VZ (N + c) c) u c) N N :=
    matEq_trans (matMul_vcat_left Ctop Cbot Jk_R u c (N + N) N)
      (matEq_vcatMat hCtop_Jk hCbot_Jk)
  have hCup_detEq := rationalEq_trans (determinant_congr_matEq _ _ N hCup_tri)
    (determinant_blockLowerTri (rowBasis p TkDY (N + u) u) Abl_k (rowBasis p VZ (N + c) c) u c)
  have hCup_vm := value_multiply p (determinant (rowBasis p TkDY (N + u) u) u)
    (determinant (rowBasis p VZ (N + c) c) c) hp hTkDet.andE₁ hVZDet.andE₁
  have hCup_det := congr_value p (determinant (matMul Cup Jk_R N (N + N) N) N) _
    hp hCup_vm.andE₁ hCup_detEq
  have hUpperJkR := rowLatticeVal_le_of_integral_comb p Jk_R Cup (N + N) N hp
    (le_add_right N N) hCupInt hCup_det.andE₁
  have hrankJkR := hUpperJkR.andE₁
  have hJkR_le : Γ ⊢[PRAAx] zle (rowLatticeVal p Jk_R (N + N) N)
      (-(ZT.ofNat (filteredCarryCost p T Y Z M u c k)) - ZT.ofNat (auxClearCost p T Z M N c)) := by
    refine zle_congr (ZT.eq_refl _) ?_ hUpperJkR.andE₂
    ipra_zlc [filteredCarryCost, auxClearCost]
        hCup_det.andE₂ + hCup_vm.andE₂ + hTkDet.andE₂ + hTk.andE₂ + hVZDet.andE₂ + hVZ.andE₂
  -- Step 3: lower bound on Jk_R
  let BJ := rowBasis p Jk_R (N + N) N
  let CJ := rowBasisCoord p Jk_R (N + N) N
  let BJR := subMat BJ zero u N c
  let LJ := ratSmithL p BJR (c + u) c
  let P := matMul (shiftPermMat c u) LJ (c + u) (c + u) (c + u)
  let MJ := matMul P BJ N N N
  let CM := matMul P CJ N N (N + N)
  have hBJdet := rowBasis_det_val p Jk_R (N + N) N hp (le_add_right N N) hrankJkR
  have hCJInt := rowBasisCoord_integral p Jk_R (N + N) N hp (le_add_right N N)
  have hP := unimodular_shiftPerm_ratSmithL p BJR u c hp
  have hPval := unimodular_det_unit p P _ N hp hP
  have hMJ_val := det_val_mul_right hp hPval.andE₁ hBJdet.andE₁
  have hCMInt : Γ ⊢[PRAAx] integralRect p CM N (N + N) :=
    integralRect_matMul p P CJ N N (N + N) hp hP.andE₁ hCJInt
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
  ipra_rcases (nonzero_mul_iff _ _).iffMp hMJ_nz as ⟨hAtlnz, hAbrnz⟩
  have hMJ_vm := value_multiply p _ _ hp hAtlnz hAbrnz
  have hMJ_vc := congr_value p (determinant MJ N) _ hp hMJ_vm.andE₁ hMJ_detEq
  let CMt := subMat CM zero zero u (N + N)
  let CMb := subMat CM u zero c (N + N)
  let Q1t := subMat CMt zero zero u N
  let Q2tL := subMat CMt zero N u u
  let Q2tR := subMat CMt zero (N + u) u c
  have hCMtInt : Γ ⊢[PRAAx] integralRect p CMt u (N + N) :=
    integralRect_subMat p CM zero zero u (N + N) N (N + N)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c))
      (le_congr (zero_add (N + N)).eqSymm (.eqRefl _) (le_refl (N + N))) hCMInt
  have hCMbInt : Γ ⊢[PRAAx] integralRect p CMb c (N + N) :=
    integralRect_subMat p CM u zero c (N + N) N (N + N) (le_refl (u + c))
      (le_congr (zero_add (N + N)).eqSymm (.eqRefl _) (le_refl (N + N))) hCMInt
  have hQ1tInt : Γ ⊢[PRAAx] integralRect p Q1t u N :=
    integralRect_subMat p CMt zero zero u N u (N + N)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_add_right N N)) hCMtInt
  have hQ2tLInt : Γ ⊢[PRAAx] integralRect p Q2tL u u :=
    integralRect_subMat p CMt zero N u u u (N + N)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (add_le_add_left _ (le_add_right u c)) hCMtInt
  have hQ2tRInt : Γ ⊢[PRAAx] integralRect p Q2tR u c :=
    integralRect_subMat p CMt zero (N + u) u c u (N + N)
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl u))
      (le_congr (add_assoc N u c).eqSymm (.eqRefl _) (le_refl (N + N))) hCMtInt
  have hCMt_split : Γ ⊢[PRAAx] _ := matEq_hcat3_subMat CMt u N u c
  have hCMt_Jk : Γ ⊢[PRAAx] matEq (matMul CMt Jk_R u (N + N) N)
      (hcatMat (matAdd (matMul Q1t (scaleMat s RY N u) u N u) Q2tL u u)
        (matAdd (matMul Q1t RZ u N c) Q2tR u c) u u c) u N :=
    matEq_trans (matMul_congr_left Jk_R u (N + N) N hCMt_split)
      (matMul_hcat_vcat_id_right Q1t Q2tL Q2tR (scaleMat s RY N u) RZ u N u c)
  have hTopRows : Γ ⊢[PRAAx] matEq (subMat MJ zero zero u N) (matMul CMt Jk_R u (N + N) N) u N :=
    matEq_trans (matEq_subMat (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N)) hMJ_CM)
      (matEq_symm (matMul_subMat_rows CM Jk_R zero u N (N + N) N
        (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u c))))
  have topBlocks := matEq_subMat_of_hcat (matEq_trans hTopRows hCMt_Jk)
  have hAtl_eq : Γ ⊢[PRAAx] matEq Atl (matAdd (matMul Q1t (scaleMat s RY N u) u N u) Q2tL u u) u u := topBlocks.andE₁
  have hQ1tRZ_zero : Γ ⊢[PRAAx] matEq (matAdd (matMul Q1t RZ u N c) Q2tR u c) (zeroMat u c) u c :=
    matEq_trans (matEq_symm topBlocks.andE₂) hMJ_tr_zero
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
      ipra_chain matEq_trans [matMul_replace_left Y u (matEq_symm hCT_eq),
        matMul_congr_left Y u N u hFiltFac.andE₂, matMul_assoc F D Y u N N u]
    have hScale : Γ ⊢[PRAAx] matEq (matMul Q1t (scaleMat s RY N u) u N u)
        (matMul F (scaleMat s DY N u) u N u) u u :=
      ipra_chain matEq_trans [scaleMat_mul_left s Q1t RY u N u,
        scaleMat_congr_matEq (rationalEq_refl s) hQ1tRY_FDY,
        matEq_symm (scaleMat_mul_left s F DY u N u)]
    exact matEq_trans hAtl_eq (matEq_trans (RationalBlockTriangular.matAdd_congr_matEq hScale
      (matEq_refl Q2tL u u)) (matEq_symm (product_row_id F Q2tL (scaleMat s DY N u) u N u)))
  have hTk_nz : Γ ⊢[PRAAx] nonzero (determinant (matMul CF TkDY u (N + u) u) u) :=
    nonzero_of_rationalEq hAtlnz (rationalEq_symm (determinant_congr_matEq Atl _ u hAtl_Tk))
  have hLowAtl := rowLatticeVal_le_of_integral_comb p TkDY CF (N + u) u hp (le_add_left u N)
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
      (le_congr (zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_add_right N N)) hCMbInt
  have hQb2RInt : Γ ⊢[PRAAx] integralRect p Qb2R c c :=
    integralRect_subMat p CMb zero (N + u) c c c (N + N)
      (le_congr (zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_congr (add_assoc N u c).eqSymm (.eqRefl _) (le_refl (N + N))) hCMbInt
  have hCGInt : Γ ⊢[PRAAx] integralRect p CG c (N + c) :=
    integralRect_hcatMat p Qb1 Qb2R c N c hQb1Int hQb2RInt
  have hBotRows : Γ ⊢[PRAAx] matEq (subMat MJ u zero c N) (matMul CMb Jk_R c (N + N) N) c N :=
    matEq_trans (matEq_subMat (le_refl (u + c))
      (le_congr (zero_add N).eqSymm (.eqRefl _) (le_refl N)) hMJ_CM)
      (matEq_symm (matMul_subMat_rows CM Jk_R u c N (N + N) N (le_refl (u + c))))
  have hCMb_Jk : Γ ⊢[PRAAx] matEq (matMul CMb Jk_R c (N + N) N)
      (hcatMat (matAdd (matMul Qb1 (scaleMat s RY N u) c N u) Qb2L c u)
        (matMul CG VZ c (N + c) c) c u c) c N :=
    ipra_chain matEq_trans [matMul_congr_left Jk_R c (N + N) N (matEq_hcat3_subMat CMb c N u c),
      matMul_hcat_vcat_id_right Qb1 Qb2L Qb2R (scaleMat s RY N u) RZ c N u c,
      matEq_hcatMat (matEq_refl _ c u) (matEq_symm (product_row_id Qb1 Qb2R RZ c N c))]
  have hAbr_VZ : Γ ⊢[PRAAx] matEq Abr (matMul CG VZ c (N + c) c) c c :=
    (matEq_subMat_of_hcat (matEq_trans hBotRows hCMb_Jk)).andE₂
  have hCGVZ_nz : Γ ⊢[PRAAx] nonzero (determinant (matMul CG VZ c (N + c) c) c) :=
    nonzero_of_rationalEq hAbrnz (rationalEq_symm (determinant_congr_matEq Abr _ c hAbr_VZ))
  have hLowAbr := rowLatticeVal_le_of_integral_comb p VZ CG (N + c) c hp (le_add_left c N)
    hCGInt hCGVZ_nz
  have hAbr_vc := congr_value p (determinant Abr c) (determinant (matMul CG VZ c (N + c) c) c) hp
    hCGVZ_nz (determinant_congr_matEq Abr (matMul CG VZ c (N + c) c) c hAbr_VZ)
  have hJkR_ge : Γ ⊢[PRAAx] zle
      (-(ZT.ofNat (filteredCarryCost p T Y Z M u c k)) - ZT.ofNat (auxClearCost p T Z M N c))
      (rowLatticeVal p Jk_R (N + N) N) := by
    have hs := zle_add hLowAtl.andE₂ hLowAbr.andE₂
    refine zle_congr ?_ ?_ hs
    · ipra_zlc [filteredCarryCost, auxClearCost] hTk.andE₂ + hVZ.andE₂
    · ipra_zlc -hAtl_vc.andE₂ - hAbr_vc.andE₂ - hMJ_vm.andE₂ - hMJ_vc.andE₂ +
          hMJ_val.andE₂ + hPval.andE₂ + hBJdet.andE₂
  have hJkReq : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p Jk_R (N + N) N)
      (-(ZT.ofNat (filteredCarryCost p T Y Z M u c k)) - ZT.ofNat (auxClearCost p T Z M N c)) :=
    zle_antisymm hJkR_le hJkR_ge
  -- The same transfer works with a scaled first block column.
  have scaled (A m : PTm n) : Γ ⊢[PRAAx] matEq
      (matMul A (hcatMat (scaleMat s Y N u) Z N u c) m N N)
      (hcatMat (scaleMat s (matMul A Y m N u) m u) (matMul A Z m N c) m u c) m N :=
    matEq_trans (matMul_hcat_right A (scaleMat s Y N u) Z m N u c)
      (matEq_hcatMat (scaleMat_mul_left s A Y m N u) (matEq_refl _ m c))
  have hTransfer : Γ ⊢[PRAAx] hasFullColRank p Jk (M + N) N ⋏
      ZT.eq (rowLatticeVal p Jk (M + N) N) (rowLatticeVal p Jk_R (N + N) N) :=
    rowLatticeVal_vcat_rowBasis T (hcatMat (scaleMat s Y N u) Z N u c)
      (identityMat N) N hp hNM (le_add_right N N) (scaled T M) (scaled R N) hrankJkR
  refine .andI hTransfer.andE₁ ?_
  ipra_zlc [filteredStackGain, filteredRowCost] hTransfer.andE₂ + hJkReq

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
  exact ZT.eq_trans hJk.andE₂ (ZT.eq_trans hStab (ZT.eq_symm hJ.andE₂))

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
  exact zle_congr (ZT.eq_symm hJk.andE₂) (ZT.eq_symm hJ.andE₂) hLe

#print axioms matMul_left_inv_right
#print axioms ratSmithL_mul_bot_zero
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
#print axioms unimodular_congr_size
#print axioms unimodular_shiftPerm_ratSmithL
#print axioms rowLatticeVal_vcat_rowBasis
#print axioms quotientStackMat_val_eq
#print axioms fixedGainStackMat_val_eq
#print axioms fixedGainStackMat_eq_quotient_of_ge_diag
#print axioms fixedGainStackMat_stabilized_ceiling

end LeanProofs.IPRA.Analysis.RationalLocalDefect


