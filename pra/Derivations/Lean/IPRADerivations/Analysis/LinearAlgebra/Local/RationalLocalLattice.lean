import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalClearing
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix

/-!
# `p`-Local Row Lattices, Filtered Sublattices `L^Z(T)`, and Stack Determinant Floors

General `p`-local lattice basis, auxiliary integrality sublattice `L^Z(T)`, and
filtered stack floor theorems outside `GRH/`:

- Section 1: Submatrix (`subMat`), zero-tail elimination (`zeroRowsFrom`,
  `matMul_zeroTail_eq_leftCols`), horizontal/block-diagonal multiplication laws
  (`matMul_hcat_right`, `matMul_hcat_blockDiag`, `rowEmbedTop`,
  `matMul_rowEmbedTop_vcat`), scaled determinant valuations
  (`determinant_scaleMat_ratio_val`, `determinant_blockDiag_scale_id_val`),
  and `integralMatrix_product_of_matMul`.
- Section 2: Constructive `p`-local row lattice basis `rowBasis p T M N`, minimal
  lattice determinant valuation `rowLatticeVal p T M N` (`μ_p(T)`), full column rank
  criterion `hasFullColRank`, universal basis factorization `rowBasis_universal_factor`,
  determinant minimality `rowLatticeVal_le_of_integral_comb`, and stacking
  monotonicity `rowLatticeVal_antitone` / `rowLatticeVal_vcat_le_top`.
- Section 3: Filtered sublattice `L^Z(T)` (`filteredRowBasis`, `filteredRowBasisCoord`),
  auxiliary clearing cost `auxClearCost` (`β_p(T, Z)`), exact equality
  `auxClearCost_eq_clearCost_TZ`, filtered lattice cost `filteredRowCost` (`t_p(T, Z)`),
  universal factorization `filteredRowBasis_universal_factor`, Lemma `lm:lem:rows`
  (`filteredRowCost_le_of_filtered_rows`, `filteredRowCost_eq_of_basis`), and
  stacking monotonicity (`filteredRowCost_antitone`, `filteredRowCost_vcat_le_top`).
- Section 4: Theorem `lm:th:stack` (`stackColTransform`, `stack_transform_integral`,
  `stack_det_floor`, `stack_gram_floor`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero qadd subst_qadd qmul canonical subst_canonical)
open GaussianRationalSyntheticDivision (qzero_canonical qzero_add qadd_congr qmul_congr
  qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarBody scalarData
  subst_scalarData scalar_body_at)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding (scalarZero scalarOne embed subst_embed embed_eq_iff embed_congr
  embed_equal embed_zero embed_one embed_multiply embed_canonical)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeFloor (integral_nonnegative two_sided_floor)
open RationalDeterminantPrimeIntegral (integral integralMatrix integral_multiply subst_integral)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix gram_matrix_floor gram_matrix_value)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_recode rationalEq_multiply_congr multiply_zero_left multiply_zero_right
  multiply_one_right)
open RationalMatrixAlgebra (condVal condVal_one condVal_zero subst_condVal subst_succ_eq_shift
  cell_congr matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
  matMul matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left matMul_id_right
  matMul_cell_embedding matMul_square_cell matEq_matMul_product subst_matMul
  addShiftBody addShiftBody_at qsum_split qsum_congr qsum_canonical
  wellFormed_congr wellFormedRect wellFormedRect_intro wellFormedRect_at wellFormedRect_matMul
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq integralRect_matMul
  integralRect_identityMat integralMatrix_of_integralRect integral_congr subst_integralRect
  identityMat subst_identityMat identityMat_diag identityMat_off
  unimodular unimodular_det_unit determinant_congr_matEq determinant_matMul
  determinant_identityMat qsum_single_term)
open RationalMatrixProductDeterminant (product subst_product)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left
  hcatMat_right integralRect_hcatMat vcatMat subst_vcatMat vcatMat_top vcatMat_bot
  integralRect_vcatMat blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_tr
  blockDiagMat_bl blockDiagMat_br integralRect_blockDiagMat determinant_blockDiag)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio subst_ratio
  value_ratio value_power congr_value value_multiply)
open RationalPrimeValuationOrder (value_one zle_refl zle_trans zle_congr zle_add
  nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalLocalSmith (minNat subst_minNat minNat_le_left minNat_le_right
  isDiagMat isDiagMat_intro subst_isDiagMat diagValBody diagValSum subst_diagValSum
  toZ_diagValSum_zero toZ_diagValSum_succ nonzero_multiply_iff determinant_diag_val
  diagProd diagProd_nonzero_iff)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  integralRect_scaleMat determinant_scaleMat ratSmithL ratSmithLinv ratSmithR ratSmithRinv
  ratSmithS subst_ratSmithL subst_ratSmithLinv subst_ratSmithR subst_ratSmithRinv subst_ratSmithS
  rat_local_smith_unimodular_left rat_local_smith_unimodular_right
  rat_local_smith_factorization rat_local_smith_off_diag_zero)
open RationalLocalClearing (isRectDiagMat isRectDiagMat_at isRectDiagMat_ratSmithS
  clearCost subst_clearCost colClearMat subst_colClearMat rowClearMat subst_rowClearMat
  colClearMat_integral colClearMat_det_val colClearMat_clears colClearMat_optimal
  rowClearMat_integral rowClearMat_det_val rowClearMat_clears rowClearMat_universal_factor
  clearDiagInvMat subst_clearDiagInvMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fin_succ_zero {k : ℕ} : Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 1 + 1)) := rfl
@[simp] private theorem up_inst_zero (a : PTm n) :
    Syn.up (Syn.inst a) (0 : Fin (n + 1 + 1)) = var 0 := rfl
@[simp] private theorem up_inst_one (a : PTm n) :
    Syn.up (Syn.inst a) (1 : Fin (n + 1 + 1)) = Syn.shift a := rfl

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

private theorem all_shift_subst {P : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] .all P)
    (t : PTm (n + 1)) :
    Γ.map Fm.shift ⊢[PRAAx]
      P.subst (Fin.cases t (fun j : Fin n => (var j.succ : PTm (n + 1)))) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      .all (P.subst (Syn.up (fun i : Fin n => (var i.succ : PTm (n + 1))))) := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_all] using h.shift
  have ha : Γ.map Fm.shift ⊢[PRAAx] P.subst (fun i => Syn.subst (Syn.inst t)
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) := by
    simpa only [Fm.subst_subst] using hs.allE t
  have hid : (fun i : Fin (n + 1) => Syn.subst (Syn.inst t)
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) =
      Fin.cases t (fun j : Fin n => (var j.succ : PTm (n + 1))) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Syn.up, Syn.subst_var, Syn.inst]
    | succ j => simp [Syn.up, Syn.shift, Syn.subst_var, Syn.inst]
  rwa [hid] at ha

@[simp] private theorem subst_cases_shift (t : PTm (n + 1)) (u : PTm n) :
    Syn.subst (Fin.cases t (fun j : Fin n => (var j.succ : PTm (n + 1)))) (Syn.shift u) =
      Syn.shift u := by
  simp only [Syn.shift, Syn.subst_subst, Function.comp_def, Syn.subst_var, Fin.cases_succ]

private theorem value_eq_congr {p p' x x' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p')
    (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] ZT.eq (value p x) (value p' x') := by
  have hpos : Γ ⊢[PRAAx] (value p x).pos ≐ (value p' x').pos := by
    ipra_congr ((value (var 0) (var 1)).pos : PTm 2) with [hp, hx]
      using [subst_numeratorOf, Foundations.GapDecision.subst_zabs,
        AnalyticNumberTheory.FactorVector.subst_val]
  have hneg : Γ ⊢[PRAAx] (value p x).neg ≐ (value p' x').neg := by
    ipra_congr ((value (var 0) (var 1)).neg : PTm 2) with [hp, hx]
      using [subst_denominatorOf, AnalyticNumberTheory.FactorVector.subst_val]
  refine ZT.derive ?_
  have epos := natEq hpos
  have eneg := natEq hneg
  simp only [ZT.toZ]
  linear_combination epos - eneg

private theorem integral_of_rationalEq (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x) (eq : Γ ⊢[PRAAx] rationalEq x y)
    (hy : Γ ⊢[PRAAx] integral p y) : Γ ⊢[PRAAx] integral p x :=
  RationalMatrixAlgebra.integral_of_rationalEq hp hx eq hy

private theorem monus_add_left (a b : PTm n) : Γ ⊢[PRAAx] PTm.monus (a + b) a ≐ b := by
  have h1 : Γ ⊢[PRAAx] PTm.monus (a + b) a ≐ PTm.monus (b + a) a := by
    ipra_congr (PTm.monus (var 0) (var 1) : PTm 2) with [LeanProofs.IPRA.add_comm a b, .eqRefl a]
      using [PTm.subst_monus]
  exact h1.eqTrans (add_monus b a)

private theorem lt_monus_of_le_lt_add {u c j : PTm n}
    (huj : Γ ⊢[PRAAx] le u j) (hj : Γ ⊢[PRAAx] lt j (u + c)) :
    Γ ⊢[PRAAx] lt (PTm.monus j u) c :=
  le_of_add_le_add_right
    (le_congr ((add_succ u (PTm.monus j u)).eqSymm.eqTrans (LeanProofs.IPRA.add_comm u _))
      (LeanProofs.IPRA.add_comm u c)
      (lt_congr (eq_add_of_le huj) (.eqRefl (u + c)) hj))

/-! ## Section 1: Finite sum cuts/shifts, submatrices, block multiplication, and scaling -/

private theorem qsum_all_zero (body : PTm 2) (N x : PTm n)
    (hz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      inst2 body (var 0) (Syn.shift x) ≐ qzero)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body N x ≐ qzero := by
  let N' := Syn.shift N
  let x' := Syn.shift x
  let invFm : Fm PTm (n + 1) := le (var 0) N' ⟶
    GaussianRationalFiniteSum.sum body (var 0) x' ≐ qzero
  have hzVar : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) N' ⟶ inst2 body (var 0) x' ≐ qzero := by
    simpa only [N', x', Syn.shift] using all_shift_var0 hz
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_qfind (by exact ⟨le_QF _ _, trivial⟩) [invFm, N', x', Fm.subst_imp, subst_le,
      Fm.subst_eq, GaussianRationalFiniteSum.subst_sum, subst_qzero]
    · exact .impI (GaussianRationalFiniteSum.sum_zero body x)
    · refine .impI ?_
      let Δ := le (succ (var 0)) N' :: invFm :: Γ.map Fm.shift
      have hkLt : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
      have ih : Δ ⊢[PRAAx] GaussianRationalFiniteSum.sum body (var 0) x' ≐ qzero :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hkLt)
      have hterm : Δ ⊢[PRAAx] inst2 body (var 0) x' ≐ qzero := Prf.impE hzVar.wk.wk hkLt
      exact (GaussianRationalFiniteSum.sum_succ body (var 0) x').eqTrans
        ((qadd_congr ih hterm).eqTrans (qzero_add qzero qzero_canonical))
  have atN : Γ ⊢[PRAAx] le N N ⟶ GaussianRationalFiniteSum.sum body N x ≐ qzero := by
    simpa only [invFm, N', x', Fm.subst_imp, Fm.subst_eq, subst_le,
      GaussianRationalFiniteSum.subst_sum, subst_qzero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hall.allE N
  exact Prf.impE atN (le_refl N)

private theorem qsum_cut_at (body : PTm 2) (m M x : PTm n) (hm : Γ ⊢[PRAAx] le m M)
    (hz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ le (Syn.shift m) (var 0) ⟶
      inst2 body (var 0) (Syn.shift x) ≐ qzero)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body M x ≐ GaussianRationalFiniteSum.sum body m x := by
  have htail : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (addShiftBody body) (PTm.monus M m)
      (pairT m x) ≐ qzero := by
    refine qsum_all_zero (addShiftBody body) (PTm.monus M m) (pairT m x) (.allI (.impI ?_))
    let m₁ := Syn.shift m
    let M₁ := Syn.shift M
    let x₁ := Syn.shift x
    let k : PTm (n + 1) := var 0
    let Δ := lt k (PTm.monus M₁ m₁) :: Γ.map Fm.shift
    have hm₁ : Δ ⊢[PRAAx] le m₁ M₁ := by
      simpa only [Δ, m₁, M₁, Fm.shift, subst_le, Syn.shift] using hm.shift.wk
    have hltSum : Δ ⊢[PRAAx] lt (m₁ + k) (m₁ + PTm.monus M₁ m₁) :=
      le_congr (add_succ m₁ k) (.eqRefl _) (LeanProofs.IPRA.add_le_add_left m₁ Prf.hyp0)
    have hltM : Δ ⊢[PRAAx] lt (m₁ + k) M₁ :=
      lt_congr (.eqRefl _) (eq_add_of_le hm₁).eqSymm hltSum
    have hleM : Δ ⊢[PRAAx] le m₁ (m₁ + k) := le_add_right m₁ k
    have hzInst : Δ ⊢[PRAAx] lt (m₁ + k) M₁ ⟶ le m₁ (m₁ + k) ⟶
        inst2 body (m₁ + k) x₁ ≐ qzero := by
      simpa only [Δ, m₁, M₁, x₁, Fm.subst_imp, subst_lt, subst_le, Fm.subst_eq, subst_inst2,
        subst_qzero, Syn.subst_var, Fin.cases_zero, subst_cases_shift] using
        (all_shift_subst hz (m₁ + k)).wk
    have hterm := Prf.impE (Prf.impE hzInst hltM) hleM
    have hsh := addShiftBody_at (Γ := Δ) body m₁ k x₁
    simpa only [Δ, m₁, M₁, x₁, k, Syn.shift, PTm.subst_monus, subst_pairT] using hsh.eqTrans hterm
  exact (qsum_congr (eq_add_of_le hm) (.eqRefl x)).eqTrans
    ((qsum_split body m (PTm.monus M m) x).eqTrans
      ((qadd_congr (.eqRefl _) htail).eqTrans (qadd_zero_right _ (qsum_canonical body m x))))

private theorem qsum_shift_eq (body1 body2 : PTm 2) (u c x1 x2 : PTm n)
    (hpref : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      inst2 body1 (var 0) (Syn.shift x1) ≐ qzero))
    (hshift : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift c) ⟶
      inst2 body1 (Syn.shift u + var 0) (Syn.shift x1) ≐ inst2 body2 (var 0) (Syn.shift x2))) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body1 (u + c) x1 ≐
      GaussianRationalFiniteSum.sum body2 c x2 := by
  have hzPref := qsum_all_zero body1 u x1 hpref
  have hcongr : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (addShiftBody body1) c (pairT u x1) ≐
      GaussianRationalFiniteSum.sum body2 c x2 := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (addShiftBody body1) body2 c
      (pairT u x1) x2 (.allI (.impI ?_))
    let u₁ := Syn.shift u
    let c₁ := Syn.shift c
    let x1₁ := Syn.shift x1
    let x2₁ := Syn.shift x2
    let k : PTm (n + 1) := var 0
    let Δ := lt k c₁ :: Γ.map Fm.shift
    have hStep := Prf.impE (all_shift_var0 hshift).wk (Prf.hyp0 : Δ ⊢[PRAAx] lt k c₁)
    have hRes := (addShiftBody_at (Γ := Δ) body1 u₁ k x1₁).eqTrans hStep
    simpa only [Δ, u₁, c₁, x1₁, x2₁, k, Syn.shift, subst_pairT] using hRes
  exact (qsum_split body1 u c x1).eqTrans
    ((qadd_congr hzPref hcongr).eqTrans (qzero_add _ (qsum_canonical body2 c x2)))

theorem subMat_zero_at (A M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (subMat A zero zero M N) i j ≐ cell A i j :=
  (subMat_at A zero zero M N i j hi hj).eqTrans
    (cell_congr (.eqRefl A) (LeanProofs.IPRA.zero_add i) (LeanProofs.IPRA.zero_add j))

theorem integralRect_subMat_zero (p A M N M' N' : PTm n)
    (hM : Γ ⊢[PRAAx] le M M') (hN : Γ ⊢[PRAAx] le N N')
    (hA : Γ ⊢[PRAAx] integralRect p A M' N') :
    Γ ⊢[PRAAx] integralRect p (subMat A zero zero M N) M N := by
  refine integralRect_intro p (subMat A zero zero M N) M N ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let M'₂ := Syn.shift (Syn.shift M')
  let N'₂ := Syn.shift (Syn.shift N')
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] le M₂ M'₂ := by
    simpa only [Δ, M₂, M'₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] le N₂ N'₂ := by
    simpa only [Δ, N₂, N'₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hN.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ M'₂ N'₂ := by
    simpa only [Δ, p₂, A₂, M'₂, N'₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hi' : Δ ⊢[PRAAx] lt (var 1) M'₂ := lt_of_lt_of_le Prf.hyp1 hM₂
  have hj' : Δ ⊢[PRAAx] lt (var 0) N'₂ := lt_of_lt_of_le Prf.hyp0 hN₂
  have hc : Δ ⊢[PRAAx] cell (subMat A₂ zero zero M₂ N₂) (var 1) (var 0) ≐ cell A₂ (var 1) (var 0) :=
    subMat_zero_at (Γ := Δ) A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hint := integral_congr (.eqRefl p₂) hc.eqSymm (integralRect_at hA₂ hi' hj')
  simpa only [Δ, p₂, A₂, M₂, N₂, Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using hint

theorem matEq_subMat_zero {A B M N M' N' : PTm n}
    (hM : Γ ⊢[PRAAx] le M M') (hN : Γ ⊢[PRAAx] le N N')
    (hAB : Γ ⊢[PRAAx] matEq A B M' N') :
    Γ ⊢[PRAAx] matEq (subMat A zero zero M N) (subMat B zero zero M N) M N := by
  refine matEq_intro (subMat A zero zero M N) (subMat B zero zero M N) M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let M'₂ := Syn.shift (Syn.shift M')
  let N'₂ := Syn.shift (Syn.shift N')
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] le M₂ M'₂ := by
    simpa only [Δ, M₂, M'₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] le N₂ N'₂ := by
    simpa only [Δ, N₂, N'₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hN.shift.shift.wk.wk
  have hAB₂ : Δ ⊢[PRAAx] matEq A₂ B₂ M'₂ N'₂ := by
    simpa only [Δ, A₂, B₂, M'₂, N'₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, Syn.shift] using hAB.shift.shift.wk.wk
  have hi' : Δ ⊢[PRAAx] lt (var 1) M'₂ := lt_of_lt_of_le Prf.hyp1 hM₂
  have hj' : Δ ⊢[PRAAx] lt (var 0) N'₂ := lt_of_lt_of_le Prf.hyp0 hN₂
  have hL : Δ ⊢[PRAAx] rationalEq (cell (subMat A₂ zero zero M₂ N₂) (var 1) (var 0))
      (cell A₂ (var 1) (var 0)) :=
    rationalEq_of_eq (subMat_zero_at (Γ := Δ) A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
  have hR : Δ ⊢[PRAAx] rationalEq (cell B₂ (var 1) (var 0))
      (cell (subMat B₂ zero zero M₂ N₂) (var 1) (var 0)) :=
    rationalEq_of_eq (subMat_zero_at (Γ := Δ) B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm
  have hres := rationalEq_trans hL (rationalEq_trans (matEq_at hAB₂ hi' hj') hR)
  simpa only [Δ, A₂, B₂, M₂, N₂, Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using hres

theorem matMul_topRows (A B m M K N : PTm n) (hm : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] matEq (matMul (subMat A zero zero m K) B m K N)
      (subMat (matMul A B M K N) zero zero m N) m N := by
  refine matEq_intro _ _ _ _ ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M)
  let K₂ := Syn.shift (Syn.shift K)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le m₂ M₂ := by
    simpa only [Δ, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hm.shift.shift.wk.wk
  have hiM : Δ ⊢[PRAAx] lt (var 1) M₂ := lt_of_lt_of_le Prf.hyp1 hm₂
  have hAcells : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K₂) ⟶
      cell (Syn.shift (matrix (subMat A₂ zero zero m₂ K₂) m₂ K₂)) (Syn.shift (var 1)) (var 0) ≐
      cell (Syn.shift (matrix A₂ M₂ K₂)) (Syn.shift (var 1)) (var 0)) := by
    refine .allI (.impI ?_)
    let Δ' := lt (var 0) (Syn.shift K₂) :: Δ.map Fm.shift
    have hi : Δ' ⊢[PRAAx] lt (Syn.shift (var 1)) (Syn.shift m₂) := by
      simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp1 : Δ ⊢[PRAAx] _).shift.wk
    have hiM' : Δ' ⊢[PRAAx] lt (Syn.shift (var 1)) (Syn.shift M₂) := by
      simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using hiM.shift.wk
    have hk : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift K₂) := Prf.hyp0
    have hLcell := matrix_lookup (Γ := Δ') (Syn.shift (subMat A₂ zero zero m₂ K₂)) (Syn.shift m₂)
      (Syn.shift K₂) (Syn.shift (var 1)) (var 0) hi hk
    have hsub : Δ' ⊢[PRAAx] cell (Syn.shift (subMat A₂ zero zero m₂ K₂)) (Syn.shift (var 1)) (var 0) ≐
        cell (Syn.shift A₂) (Syn.shift (var 1)) (var 0) := by
      simpa only [Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using
        subMat_zero_at (Γ := Δ') (Syn.shift A₂) (Syn.shift m₂) (Syn.shift K₂)
          (Syn.shift (var 1)) (var 0) hi hk
    have hRcell := matrix_lookup (Γ := Δ') (Syn.shift A₂) (Syn.shift M₂) (Syn.shift K₂)
      (Syn.shift (var 1)) (var 0) hiM' hk
    have hres := hLcell.eqTrans ((embed_congr hsub).eqTrans hRcell.eqSymm)
    simpa only [Δ', Syn.shift, subst_matrix] using hres
  have hBrefl : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K₂) ⟶
      cell (Syn.shift (matrix B₂ K₂ N₂)) (var 0) (Syn.shift (var 0)) ≐
      cell (Syn.shift (matrix B₂ K₂ N₂)) (var 0) (Syn.shift (var 0))) :=
    .allI (.impI (.eqRefl _))
  have hdot := RationalMatrixAlgebra.scalar_dot_congr_cells
    (matrix (subMat A₂ zero zero m₂ K₂) m₂ K₂) (matrix A₂ M₂ K₂)
    (matrix B₂ K₂ N₂) (matrix B₂ K₂ N₂) K₂ (var 1) (var 0) hAcells hBrefl
  have hL := matMul_cell_embedding (Γ := Δ) (subMat A₂ zero zero m₂ K₂) B₂ m₂ K₂ N₂ (var 1) (var 0)
    Prf.hyp1 Prf.hyp0
  have hR := (embed_congr (subMat_zero_at (Γ := Δ) (matMul A₂ B₂ M₂ K₂ N₂) m₂ N₂ (var 1) (var 0)
    Prf.hyp1 Prf.hyp0)).eqTrans
    (matMul_cell_embedding (Γ := Δ) A₂ B₂ M₂ K₂ N₂ (var 1) (var 0) hiM Prf.hyp0)
  have heq := (embed_eq_iff _ _).iffMp ((hL.eqTrans hdot).eqTrans hR.eqSymm)
  simpa only [Δ, A₂, B₂, m₂, M₂, K₂, N₂, Syn.shift, subst_matMul, subst_subMat,
    ConciseIPRA.PTm.subst_zero] using heq

/-- Rows `m ≤ i < M` (across columns `j < N`) of matrix `W` are rationally zero. -/
def zeroRowsFrom (W m M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ le (Syn.shift m) (var 0) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      rationalEq (cell (Syn.shift (Syn.shift W)) (var 1) (var 0)) scalarZero))

ipra_subst zeroRowsFrom [subst_lt, subst_le, RationalArgmin.subst_rationalEq, subst_cell,
  RationalGaussianEmbedding.subst_scalarZero, Syn.subst_shift, Syn.shift_subst]

theorem zeroRowsFrom_intro (W m M N : PTm n)
    (h : (lt (var 0) (Syn.shift (Syn.shift N)) :: le (Syn.shift (Syn.shift m)) (var 1) ::
      lt (var 1) (Syn.shift (Syn.shift M)) :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      rationalEq (cell (Syn.shift (Syn.shift W)) (var 1) (var 0)) scalarZero) :
    Γ ⊢[PRAAx] zeroRowsFrom W m M N := by
  refine .allI (.impI (.impI (.allI (.impI ?_))))
  simpa only [List.map_cons, List.map_map, Function.comp_apply, Fm.shift, subst_lt, subst_le,
    Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using h

theorem zeroRowsFrom_at {W m M N i j : PTm n} (h : Γ ⊢[PRAAx] zeroRowsFrom W m M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hmi : Γ ⊢[PRAAx] le m i) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell W i j) scalarZero := by
  have hiStep : Γ ⊢[PRAAx] lt i M ⟶ le m i ⟶
      .all (lt (var 0) (Syn.shift N) ⟶ rationalEq (cell (Syn.shift W) (Syn.shift i) (var 0)) scalarZero) := by
    simpa only [zeroRowsFrom, Fm.subst_imp, Fm.subst_all, subst_lt, subst_le, subst_rationalEq,
      subst_cell, RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, fin_succ_zero,
      up_inst_zero, up_inst_one] using h.allE i
  have hjAll := Prf.impE (Prf.impE hiStep hi) hmi
  have hjStep : Γ ⊢[PRAAx] lt j N ⟶ rationalEq (cell W i j) scalarZero := by
    simpa only [Fm.subst_imp, subst_lt, subst_rationalEq, subst_cell,
      RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hjAll.allE j
  exact Prf.impE hjStep hj

theorem zeroRowsFrom_ratSmithS (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] zeroRowsFrom (ratSmithS p A M N) N M N := by
  refine zeroRowsFrom_intro (ratSmithS p A M N) N M N ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: le N₂ (var 1) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk
  have hne : Δ ⊢[PRAAx] neg (var 1 ≐ var 0) :=
    .impI (lt_irrefl (var 0) Fm.bot (lt_congr (.eqRefl _) Prf.hyp0 (lt_of_lt_of_le Prf.hyp0.wk Prf.hyp1.wk)))
  have res := rat_local_smith_off_diag_zero p₂ A₂ M₂ N₂ (var 1) (var 0) hp₂ Prf.hyp1.wk Prf.hyp0 hne
  simpa only [Δ, p₂, A₂, M₂, N₂, Syn.shift, subst_ratSmithS] using res

theorem matMul_zeroTail_eq_leftCols (U W P m M N : PTm n)
    (hm : Γ ⊢[PRAAx] le m M) (hz : Γ ⊢[PRAAx] zeroRowsFrom W m M N) :
    Γ ⊢[PRAAx] matEq (matMul U W P M N)
      (matMul (subMat U zero zero P m) (subMat W zero zero m N) P m N) P N := by
  refine matEq_intro _ _ _ _ ?_
  let U₂ := Syn.shift (Syn.shift U)
  let W₂ := Syn.shift (Syn.shift W)
  let P₂ := Syn.shift (Syn.shift P)
  let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) P₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le m₂ M₂ := by
    simpa only [Δ, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hm.shift.shift.wk.wk
  have hz₂ : Δ ⊢[PRAAx] zeroRowsFrom W₂ m₂ M₂ N₂ := by
    simpa only [Δ, W₂, m₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_zeroRowsFrom, Syn.shift] using hz.shift.shift.wk.wk
  have hcut : Δ ⊢[PRAAx] scalarDot (matrix U₂ P₂ M₂) (matrix W₂ M₂ N₂) M₂ (var 1) (var 0) ≐
      scalarDot (matrix U₂ P₂ M₂) (matrix W₂ M₂ N₂) m₂ (var 1) (var 0) := by
    refine qsum_cut_at scalarBody m₂ M₂ (scalarData (matrix U₂ P₂ M₂) (matrix W₂ M₂ N₂) (var 1) (var 0)) hm₂ ?_
    refine .allI (.impI (.impI ?_))
    let Δ' := le (Syn.shift m₂) (var 0) :: lt (var 0) (Syn.shift M₂) :: Δ.map Fm.shift
    have hj' : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift N₂) := by
      simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) N₂).shift.wk.wk
    have hz₂' : Δ' ⊢[PRAAx] zeroRowsFrom (Syn.shift W₂) (Syn.shift m₂) (Syn.shift M₂) (Syn.shift N₂) := by
      simpa only [Δ', Fm.shift, subst_zeroRowsFrom, Syn.shift] using hz₂.shift.wk.wk
    have hzW : Δ' ⊢[PRAAx] rationalEq (cell (Syn.shift W₂) (var 0) (Syn.shift (var 0))) scalarZero :=
      zeroRowsFrom_at hz₂' Prf.hyp1 Prf.hyp0 hj'
    have hWk : Δ' ⊢[PRAAx] cell (Syn.shift (matrix W₂ M₂ N₂)) (var 0) (Syn.shift (var 0)) ≐ qzero := by
      have hml := matrix_lookup (Γ := Δ') (Syn.shift W₂) (Syn.shift M₂) (Syn.shift N₂)
        (var 0) (Syn.shift (var 0)) Prf.hyp1 hj'
      have hres := hml.eqTrans ((embed_equal _ _ hzW).eqTrans embed_zero)
      simpa only [Syn.shift, subst_matrix] using hres
    have hbody := scalar_body_at (Γ := Δ') (Syn.shift (matrix U₂ P₂ M₂)) (Syn.shift (matrix W₂ M₂ N₂))
      (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
    have hres := hbody.eqTrans ((qmul_congr (.eqRefl _) hWk).eqTrans (qmul_zero_right _))
    simpa only [Δ', Syn.shift, subst_scalarData, subst_matrix] using hres
  have hcongr : Δ ⊢[PRAAx] scalarDot (matrix U₂ P₂ M₂) (matrix W₂ M₂ N₂) m₂ (var 1) (var 0) ≐
      scalarDot (matrix (subMat U₂ zero zero P₂ m₂) P₂ m₂)
        (matrix (subMat W₂ zero zero m₂ N₂) m₂ N₂) m₂ (var 1) (var 0) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody m₂
      (scalarData (matrix U₂ P₂ M₂) (matrix W₂ M₂ N₂) (var 1) (var 0))
      (scalarData (matrix (subMat U₂ zero zero P₂ m₂) P₂ m₂)
        (matrix (subMat W₂ zero zero m₂ N₂) m₂ N₂) (var 1) (var 0)) (.allI (.impI ?_))
    let Δ' := lt (var 0) (Syn.shift m₂) :: Δ.map Fm.shift
    have hi' : Δ' ⊢[PRAAx] lt (Syn.shift (var 1)) (Syn.shift P₂) := by
      simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 1) P₂).shift.wk
    have hj' : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift N₂) := by
      simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) N₂).shift.wk
    have hm₂' : Δ' ⊢[PRAAx] le (Syn.shift m₂) (Syn.shift M₂) := by
      simpa only [Δ', Fm.shift, subst_le, Syn.shift] using hm₂.shift.wk
    have hkM : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift M₂) := lt_of_lt_of_le Prf.hyp0 hm₂'
    have hUk : Δ' ⊢[PRAAx] cell (Syn.shift (matrix U₂ P₂ M₂)) (Syn.shift (var 1)) (var 0) ≐
        cell (Syn.shift (matrix (subMat U₂ zero zero P₂ m₂) P₂ m₂)) (Syn.shift (var 1)) (var 0) := by
      have hLcell := matrix_lookup (Γ := Δ') (Syn.shift U₂) (Syn.shift P₂) (Syn.shift M₂)
        (Syn.shift (var 1)) (var 0) hi' hkM
      have hsub : Δ' ⊢[PRAAx] cell (Syn.shift U₂) (Syn.shift (var 1)) (var 0) ≐
          cell (Syn.shift (subMat U₂ zero zero P₂ m₂)) (Syn.shift (var 1)) (var 0) := by
        simpa only [Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using
          (subMat_zero_at (Γ := Δ') (Syn.shift U₂) (Syn.shift P₂) (Syn.shift m₂)
            (Syn.shift (var 1)) (var 0) hi' Prf.hyp0).eqSymm
      have hRcell := matrix_lookup (Γ := Δ') (Syn.shift (subMat U₂ zero zero P₂ m₂))
        (Syn.shift P₂) (Syn.shift m₂) (Syn.shift (var 1)) (var 0) hi' Prf.hyp0
      have hres := hLcell.eqTrans ((embed_congr hsub).eqTrans hRcell.eqSymm)
      simpa only [Syn.shift, subst_matrix] using hres
    have hWk : Δ' ⊢[PRAAx] cell (Syn.shift (matrix W₂ M₂ N₂)) (var 0) (Syn.shift (var 0)) ≐
        cell (Syn.shift (matrix (subMat W₂ zero zero m₂ N₂) m₂ N₂)) (var 0) (Syn.shift (var 0)) := by
      have hLcell := matrix_lookup (Γ := Δ') (Syn.shift W₂) (Syn.shift M₂) (Syn.shift N₂)
        (var 0) (Syn.shift (var 0)) hkM hj'
      have hsub : Δ' ⊢[PRAAx] cell (Syn.shift W₂) (var 0) (Syn.shift (var 0)) ≐
          cell (Syn.shift (subMat W₂ zero zero m₂ N₂)) (var 0) (Syn.shift (var 0)) := by
        simpa only [Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using
          (subMat_zero_at (Γ := Δ') (Syn.shift W₂) (Syn.shift m₂) (Syn.shift N₂)
            (var 0) (Syn.shift (var 0)) Prf.hyp0 hj').eqSymm
      have hRcell := matrix_lookup (Γ := Δ') (Syn.shift (subMat W₂ zero zero m₂ N₂))
        (Syn.shift m₂) (Syn.shift N₂) (var 0) (Syn.shift (var 0)) Prf.hyp0 hj'
      have hres := hLcell.eqTrans ((embed_congr hsub).eqTrans hRcell.eqSymm)
      simpa only [Syn.shift, subst_matrix] using hres
    have hL := scalar_body_at (Γ := Δ') (Syn.shift (matrix U₂ P₂ M₂)) (Syn.shift (matrix W₂ M₂ N₂))
      (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
    have hR := scalar_body_at (Γ := Δ') (Syn.shift (matrix (subMat U₂ zero zero P₂ m₂) P₂ m₂))
      (Syn.shift (matrix (subMat W₂ zero zero m₂ N₂) m₂ N₂)) (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
    have hres := hL.eqTrans ((qmul_congr hUk hWk).eqTrans hR.eqSymm)
    simpa only [Δ', Syn.shift, subst_scalarData, subst_matrix] using hres
  have hLcell := matMul_cell_embedding (Γ := Δ) U₂ W₂ P₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hRcell := matMul_cell_embedding (Γ := Δ) (subMat U₂ zero zero P₂ m₂) (subMat W₂ zero zero m₂ N₂)
    P₂ m₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have heq := (embed_eq_iff _ _).iffMp ((hLcell.eqTrans (hcut.eqTrans hcongr)).eqTrans hRcell.eqSymm)
  simpa only [Δ, U₂, W₂, P₂, m₂, M₂, N₂, Syn.shift, subst_matMul, subst_subMat,
    ConciseIPRA.PTm.subst_zero] using heq

theorem matMul_hcat_right (A Y Z M K u c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (hcatMat Y Z K u c) M K (u + c))
      (hcatMat (matMul A Y M K u) (matMul A Z M K c) M u c) M (u + c) := by
  refine matEq_intro _ _ _ _ ?_
  let A₂ := Syn.shift (Syn.shift A)
  let Y₂ := Syn.shift (Syn.shift Y)
  let Z₂ := Syn.shift (Syn.shift Z)
  let M₂ := Syn.shift (Syn.shift M)
  let K₂ := Syn.shift (Syn.shift K)
  let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) (u₂ + c₂) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  refine .orE (lt_or_le (var 0) u₂) ?_ ?_
  · let Δl := lt (var 0) u₂ :: Δ
    have hYcols : Δl ⊢[PRAAx] .all (lt (var 0) (Syn.shift K₂) ⟶
        cell (Syn.shift (matrix (hcatMat Y₂ Z₂ K₂ u₂ c₂) K₂ (u₂ + c₂))) (var 0) (Syn.shift (var 0)) ≐
        cell (Syn.shift (matrix Y₂ K₂ u₂)) (var 0) (Syn.shift (var 0))) := by
      refine .allI (.impI ?_)
      let Δ' := lt (var 0) (Syn.shift K₂) :: Δl.map Fm.shift
      have hk : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift K₂) := Prf.hyp0
      have hj : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift u₂) := by
        simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0 : Δl ⊢[PRAAx] _).shift.wk
      have hjSum : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (u₂ + c₂)) := by
        simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0.wk : Δl ⊢[PRAAx] lt (var 0) (u₂ + c₂)).shift.wk
      have hLcell := matrix_lookup (Γ := Δ') (Syn.shift (hcatMat Y₂ Z₂ K₂ u₂ c₂)) (Syn.shift K₂)
        (Syn.shift (u₂ + c₂)) (var 0) (Syn.shift (var 0)) hk hjSum
      have hc : Δ' ⊢[PRAAx] cell (Syn.shift (hcatMat Y₂ Z₂ K₂ u₂ c₂)) (var 0) (Syn.shift (var 0)) ≐
          cell (Syn.shift Y₂) (var 0) (Syn.shift (var 0)) := by
        simpa only [Syn.shift, subst_hcatMat, PTm.subst_add] using
          hcatMat_left (Syn.shift Y₂) (Syn.shift Z₂) (Syn.shift K₂) (Syn.shift u₂) (Syn.shift c₂)
            (var 0) (Syn.shift (var 0)) hk hj
      have hRcell := matrix_lookup (Γ := Δ') (Syn.shift Y₂) (Syn.shift K₂) (Syn.shift u₂)
        (var 0) (Syn.shift (var 0)) hk hj
      have hres := hLcell.eqTrans ((embed_congr hc).eqTrans hRcell.eqSymm)
      simpa only [Δ', Syn.shift, subst_matrix] using hres
    have hArefl : Δl ⊢[PRAAx] .all (lt (var 0) (Syn.shift K₂) ⟶
        cell (Syn.shift (matrix A₂ M₂ K₂)) (Syn.shift (var 1)) (var 0) ≐
        cell (Syn.shift (matrix A₂ M₂ K₂)) (Syn.shift (var 1)) (var 0)) :=
      .allI (.impI (.eqRefl _))
    have hdot := RationalMatrixAlgebra.scalar_dot_congr_cells
      (matrix A₂ M₂ K₂) (matrix A₂ M₂ K₂) (matrix (hcatMat Y₂ Z₂ K₂ u₂ c₂) K₂ (u₂ + c₂))
      (matrix Y₂ K₂ u₂) K₂ (var 1) (var 0) hArefl hYcols
    have hL := matMul_cell_embedding (Γ := Δl) A₂ (hcatMat Y₂ Z₂ K₂ u₂ c₂) M₂ K₂ (u₂ + c₂)
      (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk
    have hR := (embed_congr (hcatMat_left (Γ := Δl) (matMul A₂ Y₂ M₂ K₂ u₂) (matMul A₂ Z₂ M₂ K₂ c₂)
      M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0)).eqTrans
      (matMul_cell_embedding (Γ := Δl) A₂ Y₂ M₂ K₂ u₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0)
    have heq := (embed_eq_iff _ _).iffMp ((hL.eqTrans hdot).eqTrans hR.eqSymm)
    simpa only [Δl, Δ, A₂, Y₂, Z₂, M₂, K₂, u₂, c₂, Syn.shift, subst_matMul, subst_hcatMat,
      PTm.subst_add] using heq
  · let Δr := le u₂ (var 0) :: Δ
    have hjc : Δr ⊢[PRAAx] lt (PTm.monus (var 0) u₂) c₂ :=
      lt_monus_of_le_lt_add (Prf.hyp0 : Δr ⊢[PRAAx] _) (Prf.hyp0.wk : Δr ⊢[PRAAx] _)
    have hZcols : Δr ⊢[PRAAx] .all (lt (var 0) (Syn.shift K₂) ⟶
        cell (Syn.shift (matrix (hcatMat Y₂ Z₂ K₂ u₂ c₂) K₂ (u₂ + c₂))) (var 0) (Syn.shift (var 0)) ≐
        cell (Syn.shift (matrix Z₂ K₂ c₂)) (var 0) (Syn.shift (PTm.monus (var 0) u₂))) := by
      refine .allI (.impI ?_)
      let Δ' := lt (var 0) (Syn.shift K₂) :: Δr.map Fm.shift
      have hk : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift K₂) := Prf.hyp0
      have huj : Δ' ⊢[PRAAx] le (Syn.shift u₂) (Syn.shift (var 0)) := by
        simpa only [Δ', Fm.shift, subst_le, Syn.shift] using (Prf.hyp0 : Δr ⊢[PRAAx] _).shift.wk
      have hjSum : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (u₂ + c₂)) := by
        simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0.wk : Δr ⊢[PRAAx] lt (var 0) (u₂ + c₂)).shift.wk
      have hjc' : Δ' ⊢[PRAAx] lt (Syn.shift (PTm.monus (var 0) u₂)) (Syn.shift c₂) := by
        simpa only [Δ', Fm.shift, subst_lt, PTm.subst_monus, Syn.shift] using hjc.shift.wk
      have hLcell := matrix_lookup (Γ := Δ') (Syn.shift (hcatMat Y₂ Z₂ K₂ u₂ c₂)) (Syn.shift K₂)
        (Syn.shift (u₂ + c₂)) (var 0) (Syn.shift (var 0)) hk hjSum
      have hc : Δ' ⊢[PRAAx] cell (Syn.shift (hcatMat Y₂ Z₂ K₂ u₂ c₂)) (var 0) (Syn.shift (var 0)) ≐
          cell (Syn.shift Z₂) (var 0) (Syn.shift (PTm.monus (var 0) u₂)) := by
        have hbr := hcatMat_right (Γ := Δ') (Syn.shift Y₂) (Syn.shift Z₂) (Syn.shift K₂) (Syn.shift u₂)
          (Syn.shift c₂) (var 0) (Syn.shift (var 0)) hk huj
          (by simpa only [Syn.shift, PTm.subst_add] using hjSum)
        simpa only [Δ', Syn.shift, subst_hcatMat, PTm.subst_add, PTm.subst_monus] using hbr
      have hRcell := matrix_lookup (Γ := Δ') (Syn.shift Z₂) (Syn.shift K₂) (Syn.shift c₂)
        (var 0) (Syn.shift (PTm.monus (var 0) u₂)) hk hjc'
      have hres := hLcell.eqTrans ((embed_congr hc).eqTrans hRcell.eqSymm)
      simpa only [Δ', Syn.shift, subst_matrix] using hres
    have hdot : Δr ⊢[PRAAx] scalarDot (matrix A₂ M₂ K₂)
        (matrix (hcatMat Y₂ Z₂ K₂ u₂ c₂) K₂ (u₂ + c₂)) K₂ (var 1) (var 0) ≐
        scalarDot (matrix A₂ M₂ K₂) (matrix Z₂ K₂ c₂) K₂ (var 1) (PTm.monus (var 0) u₂) := by
      refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody K₂
        (scalarData (matrix A₂ M₂ K₂) (matrix (hcatMat Y₂ Z₂ K₂ u₂ c₂) K₂ (u₂ + c₂)) (var 1) (var 0))
        (scalarData (matrix A₂ M₂ K₂) (matrix Z₂ K₂ c₂) (var 1) (PTm.monus (var 0) u₂))
        (.allI (.impI ?_))
      let Δ' := lt (var 0) (Syn.shift K₂) :: Δr.map Fm.shift
      have hZk : Δ' ⊢[PRAAx] cell (Syn.shift (matrix (hcatMat Y₂ Z₂ K₂ u₂ c₂) K₂ (u₂ + c₂)))
          (var 0) (Syn.shift (var 0)) ≐
          cell (Syn.shift (matrix Z₂ K₂ c₂)) (var 0) (Syn.shift (PTm.monus (var 0) u₂)) :=
        Prf.impE (all_shift_var0 hZcols).wk (Prf.hyp0 : Δ' ⊢[PRAAx] _)
      have hLbody := scalar_body_at (Γ := Δ') (Syn.shift (matrix A₂ M₂ K₂))
        (Syn.shift (matrix (hcatMat Y₂ Z₂ K₂ u₂ c₂) K₂ (u₂ + c₂))) (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
      have hRbody := scalar_body_at (Γ := Δ') (Syn.shift (matrix A₂ M₂ K₂))
        (Syn.shift (matrix Z₂ K₂ c₂)) (Syn.shift (var 1)) (Syn.shift (PTm.monus (var 0) u₂)) (var 0)
      have hres := hLbody.eqTrans ((qmul_congr (.eqRefl _) hZk).eqTrans hRbody.eqSymm)
      simpa only [Δ', Syn.shift, subst_scalarData] using hres
    have hL := matMul_cell_embedding (Γ := Δr) A₂ (hcatMat Y₂ Z₂ K₂ u₂ c₂) M₂ K₂ (u₂ + c₂)
      (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk
    have hR := (embed_congr (hcatMat_right (Γ := Δr) (matMul A₂ Y₂ M₂ K₂ u₂) (matMul A₂ Z₂ M₂ K₂ c₂)
      M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk)).eqTrans
      (matMul_cell_embedding (Γ := Δr) A₂ Z₂ M₂ K₂ c₂ (var 1) (PTm.monus (var 0) u₂) Prf.hyp1.wk hjc)
    have heq := (embed_eq_iff _ _).iffMp ((hL.eqTrans hdot).eqTrans hR.eqSymm)
    simpa only [Δr, Δ, A₂, Y₂, Z₂, M₂, K₂, u₂, c₂, Syn.shift, subst_matMul, subst_hcatMat,
      PTm.subst_add] using heq

theorem matMul_hcat_blockDiag (Y Z U V M u c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat Y Z M u c) (blockDiagMat U V u c) M (u + c) (u + c))
      (hcatMat (matMul Y U M u u) (matMul Z V M c c) M u c) M (u + c) := by
  refine matEq_intro _ _ _ _ ?_
  let Y₂ := Syn.shift (Syn.shift Y)
  let Z₂ := Syn.shift (Syn.shift Z)
  let U₂ := Syn.shift (Syn.shift U)
  let V₂ := Syn.shift (Syn.shift V)
  let M₂ := Syn.shift (Syn.shift M)
  let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) (u₂ + c₂) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  refine .orE (lt_or_le (var 0) u₂) ?_ ?_
  · let Δl := lt (var 0) u₂ :: Δ
    let Pmat := hcatMat Y₂ Z₂ M₂ u₂ c₂
    let Qmat := blockDiagMat U₂ V₂ u₂ c₂
    have hcut : Δl ⊢[PRAAx] scalarDot (matrix Pmat M₂ (u₂ + c₂))
        (matrix Qmat (u₂ + c₂) (u₂ + c₂)) (u₂ + c₂) (var 1) (var 0) ≐
        scalarDot (matrix Pmat M₂ (u₂ + c₂)) (matrix Qmat (u₂ + c₂) (u₂ + c₂)) u₂ (var 1) (var 0) := by
      refine qsum_cut_at scalarBody u₂ (u₂ + c₂)
        (scalarData (matrix Pmat M₂ (u₂ + c₂)) (matrix Qmat (u₂ + c₂) (u₂ + c₂)) (var 1) (var 0))
        (le_add_right u₂ c₂) ?_
      refine .allI (.impI (.impI ?_))
      let Δ' := le (Syn.shift u₂) (var 0) :: lt (var 0) (Syn.shift (u₂ + c₂)) :: Δl.map Fm.shift
      have hj' : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift u₂) := by
        simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0 : Δl ⊢[PRAAx] _).shift.wk.wk
      have hjSum' : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (u₂ + c₂)) :=
        lt_of_lt_of_le hj' (by simpa only [Syn.shift, PTm.subst_add] using le_add_right (Syn.shift u₂) (Syn.shift c₂))
      have hBL : Δ' ⊢[PRAAx] cell (Syn.shift Qmat) (var 0) (Syn.shift (var 0)) ≐ scalarZero := by
        have hkAdd : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift u₂ + Syn.shift c₂) :=
          lt_congr (.eqRefl _) (by simp only [Syn.shift, PTm.subst_add]; exact .eqRefl _)
            (Prf.hyp1 : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift (u₂ + c₂)))
        simpa only [Δ', Qmat, Syn.shift, subst_blockDiagMat] using
          blockDiagMat_bl (Γ := Δ') (Syn.shift U₂) (Syn.shift V₂) (Syn.shift u₂) (Syn.shift c₂)
            (var 0) (Syn.shift (var 0)) Prf.hyp0 hkAdd hj'
      have hQ0 : Δ' ⊢[PRAAx] cell (Syn.shift (matrix Qmat (u₂ + c₂) (u₂ + c₂)))
          (var 0) (Syn.shift (var 0)) ≐ qzero := by
        have hml := matrix_lookup (Γ := Δ') (Syn.shift Qmat) (Syn.shift (u₂ + c₂))
          (Syn.shift (u₂ + c₂)) (var 0) (Syn.shift (var 0)) Prf.hyp1 hjSum'
        have hres := hml.eqTrans ((embed_congr hBL).eqTrans embed_zero)
        simpa only [Δ', Syn.shift, subst_matrix] using hres
      have hbody := scalar_body_at (Γ := Δ') (Syn.shift (matrix Pmat M₂ (u₂ + c₂)))
        (Syn.shift (matrix Qmat (u₂ + c₂) (u₂ + c₂))) (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
      have hres := hbody.eqTrans ((qmul_congr (.eqRefl _) hQ0).eqTrans (qmul_zero_right _))
      simpa only [Δ', Syn.shift, subst_scalarData, subst_matrix] using hres
    have hcongr : Δl ⊢[PRAAx] scalarDot (matrix Pmat M₂ (u₂ + c₂))
        (matrix Qmat (u₂ + c₂) (u₂ + c₂)) u₂ (var 1) (var 0) ≐
        scalarDot (matrix Y₂ M₂ u₂) (matrix U₂ u₂ u₂) u₂ (var 1) (var 0) := by
      refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody u₂
        (scalarData (matrix Pmat M₂ (u₂ + c₂)) (matrix Qmat (u₂ + c₂) (u₂ + c₂)) (var 1) (var 0))
        (scalarData (matrix Y₂ M₂ u₂) (matrix U₂ u₂ u₂) (var 1) (var 0)) (.allI (.impI ?_))
      let Δ' := lt (var 0) (Syn.shift u₂) :: Δl.map Fm.shift
      have hi' : Δ' ⊢[PRAAx] lt (Syn.shift (var 1)) (Syn.shift M₂) := by
        simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp1.wk : Δl ⊢[PRAAx] _).shift.wk
      have hj' : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift u₂) := by
        simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0 : Δl ⊢[PRAAx] _).shift.wk
      have hkSum : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift (u₂ + c₂)) :=
        lt_of_lt_of_le Prf.hyp0 (by simpa only [Syn.shift, PTm.subst_add] using le_add_right (Syn.shift u₂) (Syn.shift c₂))
      have hjSum : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (u₂ + c₂)) :=
        lt_of_lt_of_le hj' (by simpa only [Syn.shift, PTm.subst_add] using le_add_right (Syn.shift u₂) (Syn.shift c₂))
      have hPk : Δ' ⊢[PRAAx] cell (Syn.shift (matrix Pmat M₂ (u₂ + c₂))) (Syn.shift (var 1)) (var 0) ≐
          cell (Syn.shift (matrix Y₂ M₂ u₂)) (Syn.shift (var 1)) (var 0) := by
        have hc : Δ' ⊢[PRAAx] cell (Syn.shift Pmat) (Syn.shift (var 1)) (var 0) ≐
            cell (Syn.shift Y₂) (Syn.shift (var 1)) (var 0) := by
          simpa only [Δ', Pmat, Syn.shift, subst_hcatMat, PTm.subst_add] using
            hcatMat_left (Γ := Δ') (Syn.shift Y₂) (Syn.shift Z₂) (Syn.shift M₂) (Syn.shift u₂) (Syn.shift c₂)
              (Syn.shift (var 1)) (var 0) hi' Prf.hyp0
        have hLcell := matrix_lookup (Γ := Δ') (Syn.shift Pmat) (Syn.shift M₂) (Syn.shift (u₂ + c₂))
          (Syn.shift (var 1)) (var 0) hi' hkSum
        have hRcell := matrix_lookup (Γ := Δ') (Syn.shift Y₂) (Syn.shift M₂) (Syn.shift u₂)
          (Syn.shift (var 1)) (var 0) hi' Prf.hyp0
        have hres := hLcell.eqTrans ((embed_congr hc).eqTrans hRcell.eqSymm)
        simpa only [Δ', Syn.shift, subst_matrix] using hres
      have hQk : Δ' ⊢[PRAAx] cell (Syn.shift (matrix Qmat (u₂ + c₂) (u₂ + c₂))) (var 0) (Syn.shift (var 0)) ≐
          cell (Syn.shift (matrix U₂ u₂ u₂)) (var 0) (Syn.shift (var 0)) := by
        have hc : Δ' ⊢[PRAAx] cell (Syn.shift Qmat) (var 0) (Syn.shift (var 0)) ≐
            cell (Syn.shift U₂) (var 0) (Syn.shift (var 0)) := by
          simpa only [Δ', Qmat, Syn.shift, subst_blockDiagMat] using
            blockDiagMat_tl (Γ := Δ') (Syn.shift U₂) (Syn.shift V₂) (Syn.shift u₂) (Syn.shift c₂)
              (var 0) (Syn.shift (var 0)) Prf.hyp0 hj'
        have hLcell := matrix_lookup (Γ := Δ') (Syn.shift Qmat) (Syn.shift (u₂ + c₂)) (Syn.shift (u₂ + c₂))
          (var 0) (Syn.shift (var 0)) hkSum hjSum
        have hRcell := matrix_lookup (Γ := Δ') (Syn.shift U₂) (Syn.shift u₂) (Syn.shift u₂)
          (var 0) (Syn.shift (var 0)) Prf.hyp0 hj'
        have hres := hLcell.eqTrans ((embed_congr hc).eqTrans hRcell.eqSymm)
        simpa only [Δ', Syn.shift, subst_matrix] using hres
      have hL := scalar_body_at (Γ := Δ') (Syn.shift (matrix Pmat M₂ (u₂ + c₂)))
        (Syn.shift (matrix Qmat (u₂ + c₂) (u₂ + c₂))) (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
      have hR := scalar_body_at (Γ := Δ') (Syn.shift (matrix Y₂ M₂ u₂))
        (Syn.shift (matrix U₂ u₂ u₂)) (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
      have hres := hL.eqTrans ((qmul_congr hPk hQk).eqTrans hR.eqSymm)
      simpa only [Δ', Syn.shift, subst_scalarData, subst_matrix] using hres
    have hL := matMul_cell_embedding (Γ := Δl) Pmat Qmat M₂ (u₂ + c₂) (u₂ + c₂) (var 1) (var 0)
      Prf.hyp1.wk Prf.hyp0.wk
    have hR := (embed_congr (hcatMat_left (Γ := Δl) (matMul Y₂ U₂ M₂ u₂ u₂) (matMul Z₂ V₂ M₂ c₂ c₂)
      M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0)).eqTrans
      (matMul_cell_embedding (Γ := Δl) Y₂ U₂ M₂ u₂ u₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0)
    have heq := (embed_eq_iff _ _).iffMp ((hL.eqTrans (hcut.eqTrans hcongr)).eqTrans hR.eqSymm)
    simpa only [Δl, Δ, Pmat, Qmat, Y₂, Z₂, U₂, V₂, M₂, u₂, c₂, Syn.shift, subst_matMul,
      subst_hcatMat, subst_blockDiagMat, PTm.subst_add] using heq
  · let Δr := le u₂ (var 0) :: Δ
    let Pmat := hcatMat Y₂ Z₂ M₂ u₂ c₂
    let Qmat := blockDiagMat U₂ V₂ u₂ c₂
    have hjc : Δr ⊢[PRAAx] lt (PTm.monus (var 0) u₂) c₂ :=
      lt_monus_of_le_lt_add (Prf.hyp0 : Δr ⊢[PRAAx] _) (Prf.hyp0.wk : Δr ⊢[PRAAx] _)
    have hdot : Δr ⊢[PRAAx] scalarDot (matrix Pmat M₂ (u₂ + c₂))
        (matrix Qmat (u₂ + c₂) (u₂ + c₂)) (u₂ + c₂) (var 1) (var 0) ≐
        scalarDot (matrix Z₂ M₂ c₂) (matrix V₂ c₂ c₂) c₂ (var 1) (PTm.monus (var 0) u₂) := by
      refine qsum_shift_eq scalarBody scalarBody u₂ c₂
        (scalarData (matrix Pmat M₂ (u₂ + c₂)) (matrix Qmat (u₂ + c₂) (u₂ + c₂)) (var 1) (var 0))
        (scalarData (matrix Z₂ M₂ c₂) (matrix V₂ c₂ c₂) (var 1) (PTm.monus (var 0) u₂)) ?_ ?_
      · refine .allI (.impI ?_)
        let Δ' := lt (var 0) (Syn.shift u₂) :: Δr.map Fm.shift
        have huj' : Δ' ⊢[PRAAx] le (Syn.shift u₂) (Syn.shift (var 0)) := by
          simpa only [Δ', Fm.shift, subst_le, Syn.shift] using (Prf.hyp0 : Δr ⊢[PRAAx] _).shift.wk
        have hkSum : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift (u₂ + c₂)) :=
          lt_of_lt_of_le Prf.hyp0 (by simpa only [Syn.shift, PTm.subst_add] using le_add_right (Syn.shift u₂) (Syn.shift c₂))
        have hjSum' : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (u₂ + c₂)) := by
          simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0.wk : Δr ⊢[PRAAx] lt (var 0) (u₂ + c₂)).shift.wk
        have hTR : Δ' ⊢[PRAAx] cell (Syn.shift Qmat) (var 0) (Syn.shift (var 0)) ≐ scalarZero := by
          simpa only [Δ', Qmat, Syn.shift, subst_blockDiagMat] using
            blockDiagMat_tr (Γ := Δ') (Syn.shift U₂) (Syn.shift V₂) (Syn.shift u₂) (Syn.shift c₂)
              (var 0) (Syn.shift (var 0)) Prf.hyp0 huj'
              (by simpa only [Syn.shift, PTm.subst_add] using hjSum')
        have hQ0 : Δ' ⊢[PRAAx] cell (Syn.shift (matrix Qmat (u₂ + c₂) (u₂ + c₂)))
            (var 0) (Syn.shift (var 0)) ≐ qzero := by
          have hml := matrix_lookup (Γ := Δ') (Syn.shift Qmat) (Syn.shift (u₂ + c₂))
            (Syn.shift (u₂ + c₂)) (var 0) (Syn.shift (var 0)) hkSum hjSum'
          have hres := hml.eqTrans ((embed_congr hTR).eqTrans embed_zero)
          simpa only [Δ', Syn.shift, subst_matrix] using hres
        have hbody := scalar_body_at (Γ := Δ') (Syn.shift (matrix Pmat M₂ (u₂ + c₂)))
          (Syn.shift (matrix Qmat (u₂ + c₂) (u₂ + c₂))) (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
        have hres := hbody.eqTrans ((qmul_congr (.eqRefl _) hQ0).eqTrans (qmul_zero_right _))
        simpa only [Δ', Syn.shift, subst_scalarData, subst_matrix] using hres
      · refine .allI (.impI ?_)
        let Δ' := lt (var 0) (Syn.shift c₂) :: Δr.map Fm.shift
        let idx := Syn.shift u₂ + var 0
        have hi' : Δ' ⊢[PRAAx] lt (Syn.shift (var 1)) (Syn.shift M₂) := by
          simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp1.wk : Δr ⊢[PRAAx] _).shift.wk
        have huj' : Δ' ⊢[PRAAx] le (Syn.shift u₂) (Syn.shift (var 0)) := by
          simpa only [Δ', Fm.shift, subst_le, Syn.shift] using (Prf.hyp0 : Δr ⊢[PRAAx] _).shift.wk
        have hjSum' : Δ' ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (u₂ + c₂)) := by
          simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp0.wk : Δr ⊢[PRAAx] lt (var 0) (u₂ + c₂)).shift.wk
        have hjc' : Δ' ⊢[PRAAx] lt (Syn.shift (PTm.monus (var 0) u₂)) (Syn.shift c₂) := by
          simpa only [Δ', Fm.shift, subst_lt, PTm.subst_monus, Syn.shift] using hjc.shift.wk
        have hleIdx : Δ' ⊢[PRAAx] le (Syn.shift u₂) idx := le_add_right _ _
        have hltIdx : Δ' ⊢[PRAAx] lt idx (Syn.shift (u₂ + c₂)) := by
          have h1 : Δ' ⊢[PRAAx] lt idx (Syn.shift u₂ + Syn.shift c₂) :=
            le_congr (add_succ (Syn.shift u₂) (var 0)) (.eqRefl _) (LeanProofs.IPRA.add_le_add_left _ Prf.hyp0)
          simpa only [Syn.shift, PTm.subst_add] using h1
        have hmon : Δ' ⊢[PRAAx] PTm.monus idx (Syn.shift u₂) ≐ var 0 := monus_add_left (Syn.shift u₂) (var 0)
        have hPk : Δ' ⊢[PRAAx] cell (Syn.shift (matrix Pmat M₂ (u₂ + c₂))) (Syn.shift (var 1)) idx ≐
            cell (Syn.shift (matrix Z₂ M₂ c₂)) (Syn.shift (var 1)) (var 0) := by
          have hc : Δ' ⊢[PRAAx] cell (Syn.shift Pmat) (Syn.shift (var 1)) idx ≐
              cell (Syn.shift Z₂) (Syn.shift (var 1)) (var 0) := by
            have hbr := hcatMat_right (Γ := Δ') (Syn.shift Y₂) (Syn.shift Z₂) (Syn.shift M₂) (Syn.shift u₂)
              (Syn.shift c₂) (Syn.shift (var 1)) idx hi' hleIdx (by simpa only [Syn.shift, PTm.subst_add] using hltIdx)
            have hbr' : Δ' ⊢[PRAAx] cell (Syn.shift Pmat) (Syn.shift (var 1)) idx ≐
                cell (Syn.shift Z₂) (Syn.shift (var 1)) (PTm.monus idx (Syn.shift u₂)) := by
              simpa only [Pmat, Syn.shift, subst_hcatMat, PTm.subst_add] using hbr
            exact hbr'.eqTrans (cell_congr (.eqRefl _) (.eqRefl _) hmon)
          have hLcell := matrix_lookup (Γ := Δ') (Syn.shift Pmat) (Syn.shift M₂) (Syn.shift (u₂ + c₂))
            (Syn.shift (var 1)) idx hi' hltIdx
          have hRcell := matrix_lookup (Γ := Δ') (Syn.shift Z₂) (Syn.shift M₂) (Syn.shift c₂)
            (Syn.shift (var 1)) (var 0) hi' Prf.hyp0
          have hres := hLcell.eqTrans ((embed_congr hc).eqTrans hRcell.eqSymm)
          simpa only [Δ', Syn.shift, subst_matrix] using hres
        have hQk : Δ' ⊢[PRAAx] cell (Syn.shift (matrix Qmat (u₂ + c₂) (u₂ + c₂))) idx (Syn.shift (var 0)) ≐
            cell (Syn.shift (matrix V₂ c₂ c₂)) (var 0) (Syn.shift (PTm.monus (var 0) u₂)) := by
          have hc : Δ' ⊢[PRAAx] cell (Syn.shift Qmat) idx (Syn.shift (var 0)) ≐
              cell (Syn.shift V₂) (var 0) (Syn.shift (PTm.monus (var 0) u₂)) := by
            have hbr := blockDiagMat_br (Γ := Δ') (Syn.shift U₂) (Syn.shift V₂) (Syn.shift u₂) (Syn.shift c₂)
              idx (Syn.shift (var 0)) hleIdx (by simpa only [Syn.shift, PTm.subst_add] using hltIdx)
              huj' (by simpa only [Syn.shift, PTm.subst_add] using hjSum')
            have hbr' : Δ' ⊢[PRAAx] cell (Syn.shift Qmat) idx (Syn.shift (var 0)) ≐
                cell (Syn.shift V₂) (PTm.monus idx (Syn.shift u₂))
                  (PTm.monus (Syn.shift (var 0)) (Syn.shift u₂)) := by
              simpa only [Qmat, Syn.shift, subst_blockDiagMat] using hbr
            exact hbr'.eqTrans (cell_congr (.eqRefl _) hmon
              (by simp only [Syn.shift, PTm.subst_monus]; exact .eqRefl _))
          have hLcell := matrix_lookup (Γ := Δ') (Syn.shift Qmat) (Syn.shift (u₂ + c₂))
            (Syn.shift (u₂ + c₂)) idx (Syn.shift (var 0)) hltIdx hjSum'
          have hRcell := matrix_lookup (Γ := Δ') (Syn.shift V₂) (Syn.shift c₂) (Syn.shift c₂)
            (var 0) (Syn.shift (PTm.monus (var 0) u₂)) Prf.hyp0 hjc'
          have hres := hLcell.eqTrans ((embed_congr hc).eqTrans hRcell.eqSymm)
          simpa only [Δ', Syn.shift, subst_matrix] using hres
        have hL := scalar_body_at (Γ := Δ') (Syn.shift (matrix Pmat M₂ (u₂ + c₂)))
          (Syn.shift (matrix Qmat (u₂ + c₂) (u₂ + c₂))) (Syn.shift (var 1)) (Syn.shift (var 0)) idx
        have hR := scalar_body_at (Γ := Δ') (Syn.shift (matrix Z₂ M₂ c₂))
          (Syn.shift (matrix V₂ c₂ c₂)) (Syn.shift (var 1)) (Syn.shift (PTm.monus (var 0) u₂)) (var 0)
        have hres := hL.eqTrans ((qmul_congr hPk hQk).eqTrans hR.eqSymm)
        simpa only [Δ', idx, Syn.shift, subst_scalarData, subst_matrix] using hres
    have hL := matMul_cell_embedding (Γ := Δr) Pmat Qmat M₂ (u₂ + c₂) (u₂ + c₂) (var 1) (var 0)
      Prf.hyp1.wk Prf.hyp0.wk
    have hR := (embed_congr (hcatMat_right (Γ := Δr) (matMul Y₂ U₂ M₂ u₂ u₂) (matMul Z₂ V₂ M₂ c₂ c₂)
      M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk)).eqTrans
      (matMul_cell_embedding (Γ := Δr) Z₂ V₂ M₂ c₂ c₂ (var 1) (PTm.monus (var 0) u₂) Prf.hyp1.wk hjc)
    have heq := (embed_eq_iff _ _).iffMp ((hL.eqTrans hdot).eqTrans hR.eqSymm)
    simpa only [Δr, Δ, Pmat, Qmat, Y₂, Z₂, U₂, V₂, M₂, u₂, c₂, Syn.shift, subst_matMul,
      subst_hcatMat, subst_blockDiagMat, PTm.subst_add] using heq

/-- Canonical projection `M₁ × (M₁ + M₂)` selecting the top `M₁` rows of a vertical stack. -/
def rowEmbedTop (M1 M2 : PTm n) : PTm n :=
  subMat (identityMat (M1 + M2)) zero zero M1 (M1 + M2)

ipra_subst rowEmbedTop [subst_subMat, subst_identityMat, PTm.subst_add, ConciseIPRA.PTm.subst_zero]

theorem rowEmbedTop_integral (p M1 M2 : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (rowEmbedTop M1 M2) M1 (M1 + M2) :=
  integralRect_subMat_zero p (identityMat (M1 + M2)) M1 (M1 + M2) (M1 + M2) (M1 + M2)
    (le_add_right M1 M2) (le_refl _) (integralRect_identityMat p (M1 + M2) hp)

theorem matMul_rowEmbedTop_vcat (T1 T2 M1 M2 N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (rowEmbedTop M1 M2) (vcatMat T1 T2 M1 M2 N) M1 (M1 + M2) N)
      T1 M1 N := by
  refine matEq_intro _ _ _ _ ?_
  let T1₂ := Syn.shift (Syn.shift T1)
  let T2₂ := Syn.shift (Syn.shift T2)
  let M1₂ := Syn.shift (Syn.shift M1)
  let M2₂ := Syn.shift (Syn.shift M2)
  let N₂ := Syn.shift (Syn.shift N)
  let E₂ := rowEmbedTop M1₂ M2₂
  let V₂ := vcatMat T1₂ T2₂ M1₂ M2₂ N₂
  let Δ := lt (var 0) N₂ :: lt (var 1) M1₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hiSum : Δ ⊢[PRAAx] lt (var 1) (M1₂ + M2₂) := lt_of_lt_of_le Prf.hyp1 (le_add_right M1₂ M2₂)
  have hit : Δ ⊢[PRAAx] inst2 scalarBody (var 1)
      (scalarData (matrix E₂ M1₂ (M1₂ + M2₂)) (matrix V₂ (M1₂ + M2₂) N₂) (var 1) (var 0)) ≐
      embed (cell T1₂ (var 1) (var 0)) := by
    have hE := (matrix_lookup E₂ M1₂ (M1₂ + M2₂) (var 1) (var 1) Prf.hyp1 hiSum).eqTrans
      ((embed_congr ((subMat_zero_at (identityMat (M1₂ + M2₂)) M1₂ (M1₂ + M2₂) (var 1) (var 1)
        Prf.hyp1 hiSum).eqTrans (identityMat_diag (M1₂ + M2₂) (var 1) (var 1) hiSum hiSum (.eqRefl _)))).eqTrans
        embed_one)
    have hV := (matrix_lookup V₂ (M1₂ + M2₂) N₂ (var 1) (var 0) hiSum Prf.hyp0).eqTrans
      (embed_congr (vcatMat_top T1₂ T2₂ M1₂ M2₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
    have hbody := scalar_body_at (Γ := Δ) (matrix E₂ M1₂ (M1₂ + M2₂)) (matrix V₂ (M1₂ + M2₂) N₂)
      (var 1) (var 0) (var 1)
    exact hbody.eqTrans ((qmul_congr hE hV).eqTrans
      (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (embed_canonical _)))
  have hzero : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (M1₂ + M2₂)) ⟶
      neg (var 0 ≐ Syn.shift (var 1)) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix E₂ M1₂ (M1₂ + M2₂)) (matrix V₂ (M1₂ + M2₂) N₂)
          (var 1) (var 0))) ≐ qzero) := by
    refine .allI (.impI (.impI ?_))
    let Δ' := neg (var 0 ≐ Syn.shift (var 1)) :: lt (var 0) (Syn.shift (M1₂ + M2₂)) :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift (M1₂ + M2₂)) := Prf.hyp1
    have hkAdd : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift M1₂ + Syn.shift M2₂) := by
      simpa only [Syn.shift, PTm.subst_add] using hk
    have hi1 : Δ' ⊢[PRAAx] lt (Syn.shift (var 1)) (Syn.shift M1₂) := by
      simpa only [Δ', Fm.shift, subst_lt, Syn.shift] using (Prf.hyp1 : Δ ⊢[PRAAx] _).shift.wk.wk
    have hi1Add : Δ' ⊢[PRAAx] lt (Syn.shift (var 1)) (Syn.shift M1₂ + Syn.shift M2₂) :=
      lt_of_lt_of_le hi1 (le_add_right (Syn.shift M1₂) (Syn.shift M2₂))
    have hne : Δ' ⊢[PRAAx] neg (Syn.shift (var 1) ≐ var 0) :=
      .impI (.impE (Prf.hyp0 : Δ' ⊢[PRAAx] _).wk Prf.hyp0.eqSymm)
    have hE0 : Δ' ⊢[PRAAx] cell (Syn.shift (matrix E₂ M1₂ (M1₂ + M2₂))) (Syn.shift (var 1)) (var 0) ≐ qzero := by
      have hc : Δ' ⊢[PRAAx] cell (Syn.shift E₂) (Syn.shift (var 1)) (var 0) ≐ scalarZero := by
        simpa only [E₂, rowEmbedTop, Syn.shift, subst_subMat, subst_identityMat, PTm.subst_add,
          ConciseIPRA.PTm.subst_zero] using
          (subMat_zero_at (Γ := Δ') (identityMat (Syn.shift M1₂ + Syn.shift M2₂)) (Syn.shift M1₂)
            (Syn.shift M1₂ + Syn.shift M2₂) (Syn.shift (var 1)) (var 0) hi1 hkAdd).eqTrans
            (identityMat_off (Syn.shift M1₂ + Syn.shift M2₂) (Syn.shift (var 1)) (var 0) hi1Add hkAdd hne)
      have hml := matrix_lookup (Γ := Δ') (Syn.shift E₂) (Syn.shift M1₂) (Syn.shift (M1₂ + M2₂))
        (Syn.shift (var 1)) (var 0) hi1 hk
      have hres := hml.eqTrans ((embed_congr hc).eqTrans embed_zero)
      simpa only [Syn.shift, subst_matrix] using hres
    have hbody := scalar_body_at (Γ := Δ') (Syn.shift (matrix E₂ M1₂ (M1₂ + M2₂)))
      (Syn.shift (matrix V₂ (M1₂ + M2₂) N₂)) (Syn.shift (var 1)) (Syn.shift (var 0)) (var 0)
    have hres := hbody.eqTrans ((qmul_congr hE0 (.eqRefl _)).eqTrans (qmul_zero_left _))
    simpa only [Δ', Syn.shift, subst_scalarData, subst_matrix] using hres
  have hsum : Δ ⊢[PRAAx] scalarDot (matrix E₂ M1₂ (M1₂ + M2₂)) (matrix V₂ (M1₂ + M2₂) N₂)
      (M1₂ + M2₂) (var 1) (var 0) ≐ embed (cell T1₂ (var 1) (var 0)) :=
    qsum_single_term scalarBody (M1₂ + M2₂) (var 1)
      (scalarData (matrix E₂ M1₂ (M1₂ + M2₂)) (matrix V₂ (M1₂ + M2₂) N₂) (var 1) (var 0))
      (embed (cell T1₂ (var 1) (var 0))) hiSum (embed_canonical _) hit hzero
  have heq := (embed_eq_iff _ _).iffMp ((matMul_cell_embedding E₂ V₂ M1₂ (M1₂ + M2₂) N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans hsum)
  simpa only [Δ, E₂, V₂, T1₂, T2₂, M1₂, M2₂, N₂, Syn.shift, subst_matMul, subst_rowEmbedTop,
    subst_vcatMat, PTm.subst_add] using heq

theorem determinant_scaleMat_ratio_val (p U u a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] nonzero (determinant U u)) :
    Γ ⊢[PRAAx] nonzero (determinant (scaleMat (ratio p a b) U u u) u) ⋏
      ZT.eq (value p (determinant (scaleMat (ratio p a b) U u u) u))
        (ZT.ofNat u * ⟨a, b⟩ + value p (determinant U u)) := by
  have vr := value_ratio p a b hp
  have vp := value_power p (ratio p a b) u hp vr.andE₁
  have vm := value_multiply p (power (ratio p a b) u) (determinant U u) hp vp.andE₁ hU
  have hde := determinant_scaleMat (Γ := Γ) (ratio p a b) U u
  have hc := congr_value p (determinant (scaleMat (ratio p a b) U u u) u)
    (multiply (power (ratio p a b) u) (determinant U u)) hp vm.andE₁ hde
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq vm.andE₂
  have eP := ZT.toZ_eq vp.andE₂
  have eR := ZT.toZ_eq vr.andE₂
  rw [eC, eM]
  simp only [ZT.toZ_add, ZT.toZ_mul, eP, eR]

theorem determinant_blockDiag_scale_id_val (p U u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hU : Γ ⊢[PRAAx] nonzero (determinant U u)) :
    let V := blockDiagMat (scaleMat (ratio p k.neg k.pos) U u u) (identityMat c) u c
    Γ ⊢[PRAAx] nonzero (determinant V (u + c)) ⋏
      ZT.eq (value p (determinant V (u + c))) (value p (determinant U u) - ZT.ofNat u * k) := by
  intro V
  let A := scaleMat (ratio p k.neg k.pos) U u u
  have hDetId : Γ ⊢[PRAAx] rationalEq (determinant V (u + c)) (determinant A u) :=
    rationalEq_trans (determinant_blockDiag A (identityMat c) u c)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl (determinant A u))
        (determinant_identityMat c))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_right (determinant A u)))
          (rationalEq_recode (determinant A u))))
  have hAval := determinant_scaleMat_ratio_val p U u k.neg k.pos hp hU
  have hc := congr_value p (determinant V (u + c)) (determinant A u) hp hAval.andE₁ hDetId
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eA := ZT.toZ_eq hAval.andE₂
  rw [eC, eA]
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul]
  simp only [ZT.toZ]
  ring

theorem integralMatrix_product_of_matMul (p D B V m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p (matMul (matMul D B m m m) V m m m) m m) :
    Γ ⊢[PRAAx] integralMatrix p (product (product D B m) V m) m := by
  have hwfProd : ∀ (X Y : PTm n), Γ ⊢[PRAAx] wellFormedRect (product X Y m) m m := by
    intro X Y
    refine wellFormedRect_intro (product X Y m) m m ?_
    let X₂ := Syn.shift (Syn.shift X)
    let Y₂ := Syn.shift (Syn.shift Y)
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hcell := matMul_square_cell (Γ := Δ) X₂ Y₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hwf : Δ ⊢[PRAAx] RationalNormalForm.wellFormed (cell (matMul X₂ Y₂ m₂ m₂ m₂) (var 1) (var 0)) :=
      wellFormedRect_at (wellFormedRect_matMul (Γ := Δ) X₂ Y₂ m₂ m₂ m₂) Prf.hyp1 Prf.hyp0
    simpa only [Δ, X₂, Y₂, m₂, Syn.shift, subst_product] using wellFormed_congr hcell.eqSymm hwf
  have heq : Γ ⊢[PRAAx] matEq (product (product D B m) V m)
      (matMul (matMul D B m m m) V m m m) m m :=
    matEq_symm (matEq_trans (matMul_congr_left V m m m (matEq_matMul_product D B m))
      (matEq_matMul_product (product D B m) V m))
  exact integralMatrix_of_integralRect
    (integralRect_congr_matEq p (product (product D B m) V m)
      (matMul (matMul D B m m m) V m m m) m m hp (hwfProd (product D B m) V) heq h)

/-! ## Section 2: `p`-local row lattice basis, minimal valuation `μ_p(T)`, and monotonicity -/

/-- `N × M` `p`-integral row-combination matrix extracting the top `N` rows of `ratSmithL p T M N`. -/
def rowBasisCoord (p T M N : PTm n) : PTm n :=
  subMat (ratSmithL p T M N) zero zero N M

/-- `M × N` `p`-integral left span factor reconstructing `T` from its row lattice basis. -/
def rowBasisSpan (p T M N : PTm n) : PTm n :=
  subMat (ratSmithLinv p T M N) zero zero M N

/-- Explicit `N × N` `p`-local basis `rowBasis p T M N := rowBasisCoord p T M N · T` for `L(T)`. -/
def rowBasis (p T M N : PTm n) : PTm n :=
  matMul (rowBasisCoord p T M N) T N M N

/-- Signed `p`-adic valuation `μ_p(T) = ∑_{j < N} v_p(cell (ratSmithS p T M N) j j)` of `L(T)`. -/
def rowLatticeVal (p T M N : PTm n) : ZT n :=
  diagValSum p (ratSmithS p T M N) N

/-- Formula expressing that `T` (`M × N`) has full `p`-adic column rank `N`. -/
def hasFullColRank (p T M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    nonzero (cell (Syn.shift (ratSmithS p T M N)) (var 0) (var 0)))

ipra_subst rowBasisCoord [subst_subMat, subst_ratSmithL, ConciseIPRA.PTm.subst_zero]
ipra_subst rowBasisSpan [subst_subMat, subst_ratSmithLinv, ConciseIPRA.PTm.subst_zero]
ipra_subst rowBasis [subst_matMul, subst_rowBasisCoord]
@[simp] theorem subst_hasFullColRank {l : ℕ} (σ : Fin n → PTm l) (p T M N : PTm n) :
    (hasFullColRank p T M N).subst σ =
      hasFullColRank (Syn.subst σ p) (Syn.subst σ T) (Syn.subst σ M) (Syn.subst σ N) := by
  simp only [hasFullColRank, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
    Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_ratSmithS]

@[simp] theorem subst_rowLatticeVal {l : ℕ} (σ : Fin n → PTm l) (p T M N : PTm n) :
    ZT.subst σ (rowLatticeVal p T M N) =
      rowLatticeVal (Syn.subst σ p) (Syn.subst σ T) (Syn.subst σ M) (Syn.subst σ N) := by
  simp only [rowLatticeVal, subst_diagValSum, subst_ratSmithS]

theorem rowBasisCoord_integral (p T M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] integralRect p (rowBasisCoord p T M N) N M :=
  integralRect_subMat_zero p (ratSmithL p T M N) N M M M hNM (le_refl M)
    (rat_local_smith_unimodular_left p T M N hp).andE₁

theorem rowBasisSpan_integral (p T M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] integralRect p (rowBasisSpan p T M N) M N :=
  integralRect_subMat_zero p (ratSmithLinv p T M N) M N M M (le_refl M) hNM
    (rat_local_smith_unimodular_left p T M N hp).andE₂.andE₁

private theorem rat_local_smith_L_mul_eq (p T M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (matMul (ratSmithL p T M N) T M M N)
      (matMul (ratSmithS p T M N) (ratSmithRinv p T M N) M N N) M N := by
  let L := ratSmithL p T M N
  let R := ratSmithR p T M N
  let Rinv := ratSmithRinv p T M N
  let S := ratSmithS p T M N
  have hRR := (rat_local_smith_unimodular_right p T M N hp).andE₂.andE₂.andE₁
  have hfac := rat_local_smith_factorization p T M N hp
  have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (matMul L T M M N) M N)
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul L T M M N) M N N (matEq_symm hRR)
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul L T M M N) R Rinv M N N N)
  have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv M N N (matEq_symm hfac)
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))

private theorem rat_local_smith_inv_factor (p T M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq T
      (matMul (matMul (ratSmithLinv p T M N) (ratSmithS p T M N) M M N)
        (ratSmithRinv p T M N) M N N) M N := by
  let L := ratSmithL p T M N
  let Linv := ratSmithLinv p T M N
  let S := ratSmithS p T M N
  let Rinv := ratSmithRinv p T M N
  have hLinvL := (rat_local_smith_unimodular_left p T M N hp).andE₂.andE₂.andE₂
  have h1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left T M N)
  have h2 : Γ ⊢[PRAAx] _ := matMul_congr_left T M M N (matEq_symm hLinvL)
  have h3 : Γ ⊢[PRAAx] _ := matMul_assoc Linv L T M M M N
  have h4 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv M M N (rat_local_smith_L_mul_eq p T M N hp)
  have h5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Linv S Rinv M M N N)
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matEq_trans h4 h5)))

theorem rowBasis_eq_topSmith_Rinv (p T M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] matEq (rowBasis p T M N)
      (matMul (subMat (ratSmithS p T M N) zero zero N N) (ratSmithRinv p T M N) N N N) N N := by
  let L := ratSmithL p T M N
  let S := ratSmithS p T M N
  let Rinv := ratSmithRinv p T M N
  have h1 := matMul_topRows L T N M M N hNM
  have h2 := matEq_subMat_zero hNM (le_refl N) (rat_local_smith_L_mul_eq p T M N hp)
  have h3 := matEq_symm (matMul_topRows S Rinv N M N N hNM)
  exact matEq_trans h1 (matEq_trans h2 h3)

theorem rowBasis_span_eq (p T M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] matEq T (matMul (rowBasisSpan p T M N) (rowBasis p T M N) M N N) M N := by
  let Linv := ratSmithLinv p T M N
  let S := ratSmithS p T M N
  let Rinv := ratSmithRinv p T M N
  have hzS := zeroRowsFrom_ratSmithS p T M N hp
  have hTail := matMul_zeroTail_eq_leftCols Linv S M N M N hNM hzS
  have h1 := rat_local_smith_inv_factor p T M N hp
  have h2 := matMul_congr_left Rinv M N N hTail
  have h3 : Γ ⊢[PRAAx] _ :=
    matMul_assoc (subMat Linv zero zero M N) (subMat S zero zero N N) Rinv M N N N
  have h4 := matMul_congr_right (rowBasisSpan p T M N) M N N
    (matEq_symm (rowBasis_eq_topSmith_Rinv p T M N hp hNM))
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 h4))

private theorem isDiagMat_subMat_ratSmithS (p T M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] isDiagMat (subMat (ratSmithS p T M N) zero zero N N) N := by
  refine isDiagMat_intro (subMat (ratSmithS p T M N) zero zero N N) N ?_
  let p₂ := Syn.shift (Syn.shift p)
  let T₂ := Syn.shift (Syn.shift T)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let S₂ := ratSmithS p₂ T₂ M₂ N₂
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) N₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk
  have hNM₂ : Δ ⊢[PRAAx] le N₂ M₂ := by
    simpa only [Δ, N₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hNM.shift.shift.wk.wk.wk
  have hiM : Δ ⊢[PRAAx] lt (var 1) M₂ := lt_of_lt_of_le Prf.hyp1.wk hNM₂
  have hS0 := isRectDiagMat_at (isRectDiagMat_ratSmithS p₂ T₂ M₂ N₂ hp₂) hiM Prf.hyp1 Prf.hyp0
  have hsub : Δ ⊢[PRAAx] rationalEq (cell (subMat S₂ zero zero N₂ N₂) (var 1) (var 0))
      (cell S₂ (var 1) (var 0)) :=
    rationalEq_of_eq (subMat_zero_at (Γ := Δ) S₂ N₂ N₂ (var 1) (var 0)
      (Prf.hyp1 : (lt (var 0) N₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] _).wk
      Prf.hyp1)
  have hres := rationalEq_trans hsub hS0
  simpa only [Δ, p₂, T₂, M₂, N₂, S₂, Syn.shift, subst_subMat, subst_ratSmithS,
    ConciseIPRA.PTm.subst_zero] using hres

private theorem diagValSum_subMat_zero (p S N : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (diagValSum p (subMat S zero zero N N) N) (diagValSum p S N) := by
  let p₁ := Syn.shift p
  let S₁ := Syn.shift S
  let N₁ := Syn.shift N
  let T₁ := subMat S₁ zero zero N₁ N₁
  let invFm : Fm PTm (n + 1) := le (var 0) N₁ ⟶
    ZT.eq (diagValSum p₁ T₁ (var 0)) (diagValSum p₁ S₁ (var 0))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_qfind (by trivial) [invFm, T₁, p₁, S₁, N₁, Fm.subst_imp, subst_le, ZT.subst_eq,
      subst_diagValSum, subst_subMat, ConciseIPRA.PTm.subst_zero]
    · refine .impI ?_
      let Δ₀ := le zero N :: Γ
      change Δ₀ ⊢[PRAAx] ZT.eq (diagValSum p (subMat S zero zero N N) zero) (diagValSum p S zero)
      refine ZT.derive ?_
      rw [toZ_diagValSum_zero, toZ_diagValSum_zero]
    · refine .impI ?_
      let Δ := le (succ (var 0)) N₁ :: invFm :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ T₁ (succ (var 0))) (diagValSum p₁ S₁ (succ (var 0)))
      have hlt : Δ ⊢[PRAAx] lt (var 0) N₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ T₁ (var 0)) (diagValSum p₁ S₁ (var 0)) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hcell := subMat_zero_at S₁ N₁ N₁ (var 0) (var 0) hlt hlt
      have hv := value_eq_congr (.eqRefl p₁) hcell
      refine ZT.derive ?_
      rw [toZ_diagValSum_succ, toZ_diagValSum_succ, ZT.toZ_eq hih, ZT.toZ_eq hv]
  have hInst : Γ ⊢[PRAAx] le N N ⟶
      ZT.eq (diagValSum p (subMat S zero zero N N) N) (diagValSum p S N) := by
    simpa only [invFm, T₁, p₁, S₁, N₁, Fm.subst_imp, subst_le, ZT.subst_eq, subst_diagValSum,
      subst_subMat, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hall.allE N
  exact Prf.impE hInst (le_refl N)

theorem rowBasis_det_val (p T M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N) :
    Γ ⊢[PRAAx] nonzero (determinant (rowBasis p T M N) N) ⋏
      ZT.eq (value p (determinant (rowBasis p T M N) N)) (rowLatticeVal p T M N) := by
  let S := ratSmithS p T M N
  let Stop := subMat S zero zero N N
  let Rinv := ratSmithRinv p T M N
  have hTopNz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      nonzero (cell (Syn.shift Stop) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hS0 : Δ ⊢[PRAAx] nonzero (cell (Syn.shift S) (var 0) (var 0)) :=
      Prf.impE (all_shift_var0 hrank).wk Prf.hyp0
    have hcell : Δ ⊢[PRAAx] cell (Syn.shift Stop) (var 0) (var 0) ≐
        cell (Syn.shift S) (var 0) (var 0) := by
      simpa only [Δ, Stop, S, Syn.shift, subst_subMat, subst_ratSmithS,
        ConciseIPRA.PTm.subst_zero] using
        subMat_zero_at (Γ := Δ) (Syn.shift S) (Syn.shift N) (Syn.shift N) (var 0) (var 0)
          Prf.hyp0 Prf.hyp0
    exact nonzero_of_rationalEq hS0 (rationalEq_of_eq hcell)
  have hStopVal := determinant_diag_val p Stop N hp (isDiagMat_subMat_ratSmithS p T M N hp hNM) hTopNz
  have hRinvUnit := unimodular_det_unit p Rinv (ratSmithR p T M N) N hp
    (.andI (rat_local_smith_unimodular_right p T M N hp).andE₂.andE₁
      (.andI (rat_local_smith_unimodular_right p T M N hp).andE₁
        (.andI (rat_local_smith_unimodular_right p T M N hp).andE₂.andE₂.andE₂
          (rat_local_smith_unimodular_right p T M N hp).andE₂.andE₂.andE₁)))
  have hvm := value_multiply p (determinant Stop N) (determinant Rinv N) hp
    hStopVal.andE₁ hRinvUnit.andE₁
  have hdetEq := rationalEq_trans
    (determinant_congr_matEq _ _ N (rowBasis_eq_topSmith_Rinv p T M N hp hNM))
    (determinant_matMul (Γ := Γ) Stop Rinv N)
  have hc := congr_value p (determinant (rowBasis p T M N) N)
    (multiply (determinant Stop N) (determinant Rinv N)) hp hvm.andE₁ hdetEq
  have hsumEq := diagValSum_subMat_zero (Γ := Γ) p S N
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq hvm.andE₂
  have eS := ZT.toZ_eq hStopVal.andE₂
  have eR := ZT.toZ_eq hRinvUnit.andE₂
  have eSum := ZT.toZ_eq hsumEq
  rw [eC, eM, ZT.toZ_add, eS, eR, eSum, ZT.toZ_ofNat]
  dsimp only [rowLatticeVal, S]
  simp only [LeanProofs.IPRA.Q.mk_zero, map_zero]
  ring

theorem rowBasis_universal_factor (p T C P M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (hC : Γ ⊢[PRAAx] integralRect p C P M) :
    let Qmat := subMat (matMul C (ratSmithLinv p T M N) P M M) zero zero P N
    Γ ⊢[PRAAx] integralRect p Qmat P N ⋏
      matEq (matMul C T P M N) (matMul Qmat (rowBasis p T M N) P N N) P N := by
  intro Qmat
  let Linv := ratSmithLinv p T M N
  let S := ratSmithS p T M N
  let Rinv := ratSmithRinv p T M N
  have hLinvInt := (rat_local_smith_unimodular_left p T M N hp).andE₂.andE₁
  have hQInt : Γ ⊢[PRAAx] integralRect p Qmat P N :=
    integralRect_subMat_zero p (matMul C Linv P M M) P N P M (le_refl P) hNM
      (integralRect_matMul p C Linv P M M hp hC hLinvInt)
  have hCTeq : Γ ⊢[PRAAx] matEq (matMul C T P M N) (matMul Qmat (rowBasis p T M N) P N N) P N := by
    have h1 : Γ ⊢[PRAAx] _ := matMul_congr_right C P M N (rat_local_smith_inv_factor p T M N hp)
    have h2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc C (matMul Linv S M M N) Rinv P M N N)
    have h3 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv P N N
      (matEq_symm (matMul_assoc C Linv S P M M N))
    have hTail := matMul_zeroTail_eq_leftCols (matMul C Linv P M M) S P N M N hNM
      (zeroRowsFrom_ratSmithS p T M N hp)
    have h4 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv P N N hTail
    have h5 : Γ ⊢[PRAAx] _ := matMul_assoc Qmat (subMat S zero zero N N) Rinv P N N N
    have h6 : Γ ⊢[PRAAx] _ := matMul_congr_right Qmat P N N
      (matEq_symm (rowBasis_eq_topSmith_Rinv p T M N hp hNM))
    exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matEq_trans h4 (matEq_trans h5 h6))))
  exact .andI hQInt hCTeq

theorem fullColRank_of_witness (p T C M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (hC : Γ ⊢[PRAAx] integralRect p C N M)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant (matMul C T N M N) N)) :
    Γ ⊢[PRAAx] hasFullColRank p T M N := by
  let S := ratSmithS p T M N
  let Stop := subMat S zero zero N N
  let Rinv := ratSmithRinv p T M N
  have hfac := (rowBasis_universal_factor p T C N M N hp hNM hC).andE₂
  let Qmat := subMat (matMul C (ratSmithLinv p T M N) N M M) zero zero N N
  have hdet1 := rationalEq_trans (determinant_congr_matEq _ _ N hfac)
    (determinant_matMul (Γ := Γ) Qmat (rowBasis p T M N) N)
  have hnzProd := nonzero_of_rationalEq hdet (rationalEq_symm hdet1)
  have hnzBasis := ((nonzero_multiply_iff (determinant Qmat N)
    (determinant (rowBasis p T M N) N)).iffMp hnzProd).andE₂
  have hdet2 := rationalEq_trans (determinant_congr_matEq _ _ N
    (rowBasis_eq_topSmith_Rinv p T M N hp hNM)) (determinant_matMul (Γ := Γ) Stop Rinv N)
  have hnzStopRinv := nonzero_of_rationalEq hnzBasis (rationalEq_symm hdet2)
  have hnzStop := ((nonzero_multiply_iff (determinant Stop N)
    (determinant Rinv N)).iffMp hnzStopRinv).andE₁
  have hStopAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      nonzero (cell (Syn.shift Stop) (var 0) (var 0))) := by
    have hdp := (diagProd_nonzero_iff Stop N).iffMp
      (nonzero_of_rationalEq hnzStop
        (rationalEq_symm (RationalLocalSmith.determinant_diag_eq_prod Stop N
          (isDiagMat_subMat_ratSmithS p T M N hp hNM))))
    exact hdp
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hStopCell : Δ ⊢[PRAAx] nonzero (cell (Syn.shift Stop) (var 0) (var 0)) :=
    Prf.impE (all_shift_var0 hStopAll).wk Prf.hyp0
  have hcell : Δ ⊢[PRAAx] cell (Syn.shift S) (var 0) (var 0) ≐
      cell (Syn.shift Stop) (var 0) (var 0) := by
    simpa only [Δ, Stop, S, Syn.shift, subst_subMat, subst_ratSmithS,
      ConciseIPRA.PTm.subst_zero] using
      (subMat_zero_at (Γ := Δ) (Syn.shift S) (Syn.shift N) (Syn.shift N) (var 0) (var 0)
        Prf.hyp0 Prf.hyp0).eqSymm
  exact nonzero_of_rationalEq hStopCell (rationalEq_of_eq hcell)

theorem rowLatticeVal_le_of_integral_comb (p T C M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (hC : Γ ⊢[PRAAx] integralRect p C N M)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant (matMul C T N M N) N)) :
    Γ ⊢[PRAAx] hasFullColRank p T M N ⋏
      zle (rowLatticeVal p T M N) (value p (determinant (matMul C T N M N) N)) := by
  have hrank := fullColRank_of_witness p T C M N hp hNM hC hdet
  have hfac := rowBasis_universal_factor p T C N M N hp hNM hC
  let Qmat := subMat (matMul C (ratSmithLinv p T M N) N M M) zero zero N N
  have hdetEq := rationalEq_trans (determinant_congr_matEq _ _ N hfac.andE₂)
    (determinant_matMul (Γ := Γ) Qmat (rowBasis p T M N) N)
  have hnzProd := nonzero_of_rationalEq hdet (rationalEq_symm hdetEq)
  have hnzQ : Γ ⊢[PRAAx] nonzero (determinant Qmat N) :=
    ((nonzero_multiply_iff (determinant Qmat N) (determinant (rowBasis p T M N) N)).iffMp hnzProd).andE₁
  have hBdet := rowBasis_det_val p T M N hp hNM hrank
  have hvm := value_multiply p (determinant Qmat N) (determinant (rowBasis p T M N) N)
    hp hnzQ hBdet.andE₁
  have hvc := congr_value p (determinant (matMul C T N M N) N)
    (multiply (determinant Qmat N) (determinant (rowBasis p T M N) N)) hp hvm.andE₁ hdetEq
  have hQnonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant Qmat N)) :=
    integral_nonnegative p Qmat N hp (integralMatrix_of_integralRect hfac.andE₁)
  have hsumLe := zle_add hQnonneg (zle_refl (rowLatticeVal p T M N))
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + rowLatticeVal p T M N) (rowLatticeVal p T M N) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add, ZT.toZ_ofNat]
    simp only [LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  have hR : Γ ⊢[PRAAx] ZT.eq (value p (determinant Qmat N) + rowLatticeVal p T M N)
      (value p (determinant (matMul C T N M N) N)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hBdet.andE₂
    have e2 := ZT.toZ_eq hvm.andE₂
    have e3 := ZT.toZ_eq hvc.andE₂
    rw [ZT.toZ_add] at e2 ⊢
    linear_combination -e1 - e2 - e3
  exact .andI hrank (zle_congr hL hR hsumLe)

theorem rowLatticeVal_antitone (p T1 T2 E M1 M2 N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le N M1) (hN2 : Γ ⊢[PRAAx] le N M2)
    (hE : Γ ⊢[PRAAx] integralRect p E M1 M2)
    (heq : Γ ⊢[PRAAx] matEq T1 (matMul E T2 M1 M2 N) M1 N)
    (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M1 N) :
    Γ ⊢[PRAAx] hasFullColRank p T2 M2 N ⋏
      zle (rowLatticeVal p T2 M2 N) (rowLatticeVal p T1 M1 N) := by
  let C1 := rowBasisCoord p T1 M1 N
  let C2 := matMul C1 E N M1 M2
  have hC1Int := rowBasisCoord_integral p T1 M1 N hp hN1
  have hC2Int : Γ ⊢[PRAAx] integralRect p C2 N M2 :=
    integralRect_matMul p C1 E N M1 M2 hp hC1Int hE
  have hC2eq : Γ ⊢[PRAAx] matEq (matMul C2 T2 N M2 N) (rowBasis p T1 M1 N) N N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_assoc C1 E T2 N M1 M2 N
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right C1 N M1 N (matEq_symm heq)
    exact matEq_trans p1 p2
  have hdet1 := rowBasis_det_val p T1 M1 N hp hN1 hrank1
  have hdetEq := determinant_congr_matEq _ _ N hC2eq
  have hnz2 : Γ ⊢[PRAAx] nonzero (determinant (matMul C2 T2 N M2 N) N) :=
    nonzero_of_rationalEq hdet1.andE₁ hdetEq
  have hvc := congr_value p (determinant (matMul C2 T2 N M2 N) N) (determinant (rowBasis p T1 M1 N) N)
    hp hdet1.andE₁ hdetEq
  have hvalEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant (matMul C2 T2 N M2 N) N))
      (rowLatticeVal p T1 M1 N) :=
    ZT.derive ((ZT.toZ_eq hvc.andE₂).trans (ZT.toZ_eq hdet1.andE₂))
  have hbound := rowLatticeVal_le_of_integral_comb p T2 C2 M2 N hp hN2 hC2Int hnz2
  exact .andI hbound.andE₁ (zle_congr (.eqRefl _) hvalEq hbound.andE₂)

theorem rowLatticeVal_vcat_le_top (p T1 T2 M1 M2 N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le N M1) (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M1 N) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat T1 T2 M1 M2 N) (M1 + M2) N ⋏
      zle (rowLatticeVal p (vcatMat T1 T2 M1 M2 N) (M1 + M2) N) (rowLatticeVal p T1 M1 N) :=
  rowLatticeVal_antitone p T1 (vcatMat T1 T2 M1 M2 N) (rowEmbedTop M1 M2) M1 (M1 + M2) N
    hp hN1 (le_trans hN1 (le_add_right M1 M2)) (rowEmbedTop_integral p M1 M2 hp)
    (matEq_symm (matMul_rowEmbedTop_vcat T1 T2 M1 M2 N)) hrank1

/-! ## Section 3: Filtered sublattice `L^Z(T)`, `β_p(T, Z)`, `t_p(T, Z)`, and Lemma `lm:lem:rows` -/

/-- Auxiliary integrality penalty `β_p(T, Z)`: optimal right clearing exponent of `rowBasis p T M N · Z`. -/
def auxClearCost (p T Z M N c : PTm n) : PTm n :=
  clearCost p (matMul (rowBasis p T M N) Z N N c) N c

/-- Exact determinant valuation `t_p(T, Z) = μ_p(T) + β_p(T, Z)` of any `ℤ_(p)`-basis of `L^Z(T)`. -/
def filteredRowCost (p T Z M N c : PTm n) : ZT n :=
  rowLatticeVal p T M N + ZT.ofNat (auxClearCost p T Z M N c)

/-- Optimal `c × c` `p`-integral column clearing matrix `colClearMat` for `rowBasis p T M N · Z`. -/
def auxClearMat (p T Z M N c : PTm n) : PTm n :=
  colClearMat p (matMul (rowBasis p T M N) Z N N c) N c

/-- `N × M` `p`-integral row-combination matrix producing an explicit `ℤ_(p)`-basis of `L^Z(T)`. -/
def filteredRowBasisCoord (p T Z M N c : PTm n) : PTm n :=
  matMul (rowClearMat p (matMul (rowBasis p T M N) Z N N c) N c) (rowBasisCoord p T M N) N N M

/-- Explicit `N × N` `ℤ_(p)`-basis matrix `rowClearMat(...) · rowBasis` generating `L^Z(T)`. -/
def filteredRowBasis (p T Z M N c : PTm n) : PTm n :=
  matMul (rowClearMat p (matMul (rowBasis p T M N) Z N N c) N c) (rowBasis p T M N) N N N

ipra_subst auxClearCost [subst_clearCost, subst_matMul, subst_rowBasis]
ipra_subst auxClearMat [subst_colClearMat, subst_matMul, subst_rowBasis]
ipra_subst filteredRowBasisCoord [subst_matMul, subst_rowClearMat, subst_rowBasis, subst_rowBasisCoord]
ipra_subst filteredRowBasis [subst_matMul, subst_rowClearMat, subst_rowBasis]

@[simp] theorem subst_filteredRowCost {l : ℕ} (σ : Fin n → PTm l) (p T Z M N c : PTm n) :
    ZT.subst σ (filteredRowCost p T Z M N c) =
      filteredRowCost (Syn.subst σ p) (Syn.subst σ T) (Syn.subst σ Z)
        (Syn.subst σ M) (Syn.subst σ N) (Syn.subst σ c) := by
  simp only [filteredRowCost, ZT.subst_add, subst_rowLatticeVal, ZT.subst_ofNat, subst_auxClearCost]

theorem auxClearCost_eq_clearCost_TZ (p T Z M N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] auxClearCost p T Z M N c ≐ clearCost p (matMul T Z M N c) M c := by
  let D0 := rowBasis p T M N
  let DZ := matMul D0 Z N N c
  let TZ := matMul T Z M N c
  let V1 := colClearMat p DZ N c
  let V2 := colClearMat p TZ M c
  have hV1Int := colClearMat_integral p DZ N c hp
  have hV1Det := colClearMat_det_val p DZ N c hp
  have hV1Clr := colClearMat_clears p DZ N c hp
  have hV2Int := colClearMat_integral p TZ M c hp
  have hV2Det := colClearMat_det_val p TZ M c hp
  have hV2Clr := colClearMat_clears p TZ M c hp
  have hTZ_V1_eq : Γ ⊢[PRAAx] matEq (matMul TZ V1 M c c)
      (matMul (rowBasisSpan p T M N) (matMul DZ V1 N c c) M N c) M c := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left V1 M c c
      (matMul_congr_left Z M N c (rowBasis_span_eq p T M N hp hNM))
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left V1 M c c
      (matMul_assoc (rowBasisSpan p T M N) D0 Z M N N c)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc (rowBasisSpan p T M N) DZ V1 M N c c
    exact matEq_trans q1 (matEq_trans q2 q3)
  have hTZ_V1_int : Γ ⊢[PRAAx] integralRect p (matMul TZ V1 M c c) M c :=
    integralRect_congr_matEq p _ _ M c hp (wellFormedRect_matMul _ _ _ _ _) hTZ_V1_eq
      (integralRect_matMul p (rowBasisSpan p T M N) (matMul DZ V1 N c c) M N c hp
        (rowBasisSpan_integral p T M N hp hNM) hV1Clr)
  have hle1 : Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p TZ M c)) (ZT.ofNat (auxClearCost p T Z M N c)) :=
    zle_congr (.eqRefl _) hV1Det.andE₂
      (colClearMat_optimal p TZ V1 M c hp hV1Int hV1Det.andE₁ hTZ_V1_int)
  have hDZ_V2_eq : Γ ⊢[PRAAx] matEq (matMul DZ V2 N c c)
      (matMul (rowBasisCoord p T M N) (matMul TZ V2 M c c) N M c) N c := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left V2 N c c
      (matMul_assoc (rowBasisCoord p T M N) T Z N M N c)
    exact matEq_trans q1 (matMul_assoc (rowBasisCoord p T M N) TZ V2 N M c c)
  have hDZ_V2_int : Γ ⊢[PRAAx] integralRect p (matMul DZ V2 N c c) N c :=
    integralRect_congr_matEq p _ _ N c hp (wellFormedRect_matMul _ _ _ _ _) hDZ_V2_eq
      (integralRect_matMul p (rowBasisCoord p T M N) (matMul TZ V2 M c c) N M c hp
        (rowBasisCoord_integral p T M N hp hNM) hV2Clr)
  have hle2 : Γ ⊢[PRAAx] zle (ZT.ofNat (auxClearCost p T Z M N c)) (ZT.ofNat (clearCost p TZ M c)) :=
    zle_congr (.eqRefl _) hV2Det.andE₂
      (colClearMat_optimal p DZ V2 N c hp hV2Int hV2Det.andE₁ hDZ_V2_int)
  have hn1 : Γ ⊢[PRAAx] le (clearCost p TZ M c) (auxClearCost p T Z M N c) :=
    le_congr (add_zero _) (add_zero _) hle1
  have hn2 : Γ ⊢[PRAAx] le (auxClearCost p T Z M N c) (clearCost p TZ M c) :=
    le_congr (add_zero _) (add_zero _) hle2
  exact le_antisymm hn2 hn1

theorem filteredRowBasisCoord_integral (p T Z M N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] integralRect p (filteredRowBasisCoord p T Z M N c) N M :=
  integralRect_matMul p (rowClearMat p (matMul (rowBasis p T M N) Z N N c) N c)
    (rowBasisCoord p T M N) N N M hp
    (rowClearMat_integral p _ N c hp) (rowBasisCoord_integral p T M N hp hNM)

theorem filteredRowBasis_eq_coord_T (p T Z M N c : PTm n) :
    Γ ⊢[PRAAx] matEq (filteredRowBasis p T Z M N c)
      (matMul (filteredRowBasisCoord p T Z M N c) T N M N) N N :=
  matEq_symm (matMul_assoc (rowClearMat p (matMul (rowBasis p T M N) Z N N c) N c)
    (rowBasisCoord p T M N) T N N M N)

theorem filteredRowBasis_clears_aux (p T Z M N c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (matMul (filteredRowBasis p T Z M N c) Z N N c) N c := by
  let D0 := rowBasis p T M N
  let K0 := rowClearMat p (matMul D0 Z N N c) N c
  have heq : Γ ⊢[PRAAx] _ := matMul_assoc K0 D0 Z N N N c
  exact integralRect_congr_matEq p _ _ N c hp (wellFormedRect_matMul _ _ _ _ _) heq
    (rowClearMat_clears p (matMul D0 Z N N c) N c hp)

theorem filteredRowBasis_det_val (p T Z M N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N) :
    Γ ⊢[PRAAx] nonzero (determinant (filteredRowBasis p T Z M N c) N) ⋏
      ZT.eq (value p (determinant (filteredRowBasis p T Z M N c) N))
        (filteredRowCost p T Z M N c) := by
  let D0 := rowBasis p T M N
  let K0 := rowClearMat p (matMul D0 Z N N c) N c
  have hKdet := rowClearMat_det_val p (matMul D0 Z N N c) N c hp
  have hDdet := rowBasis_det_val p T M N hp hNM hrank
  have hvm := value_multiply p (determinant K0 N) (determinant D0 N) hp hKdet.andE₁ hDdet.andE₁
  have hc := congr_value p (determinant (filteredRowBasis p T Z M N c) N)
    (multiply (determinant K0 N) (determinant D0 N)) hp hvm.andE₁
    (determinant_matMul (Γ := Γ) K0 D0 N)
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq hvm.andE₂
  have eK := ZT.toZ_eq hKdet.andE₂
  have eD := ZT.toZ_eq hDdet.andE₂
  rw [eC, eM, ZT.toZ_add, eK, eD]
  simp only [filteredRowCost, auxClearCost, D0, ZT.toZ_add]
  ring

theorem filteredRowBasis_universal_factor (p T Z C P M N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (hC : Γ ⊢[PRAAx] integralRect p C P M)
    (hCTZ : Γ ⊢[PRAAx] integralRect p (matMul (matMul C T P M N) Z P N c) P c) :
    let D0 := rowBasis p T M N
    let Q0 := subMat (matMul C (ratSmithLinv p T M N) P M M) zero zero P N
    let Qmat := matMul (matMul Q0 (ratSmithLinv p (matMul D0 Z N N c) N c) P N N)
      (clearDiagInvMat p (matMul D0 Z N N c) N c N) P N N
    Γ ⊢[PRAAx] integralRect p Qmat P N ⋏
      matEq (matMul C T P M N) (matMul Qmat (filteredRowBasis p T Z M N c) P N N) P N := by
  intro D0 Q0 Qmat
  let DZ := matMul D0 Z N N c
  let K0 := rowClearMat p DZ N c
  have hRowFac := rowBasis_universal_factor p T C P M N hp hNM hC
  have hQ0DZeq : Γ ⊢[PRAAx] matEq (matMul Q0 DZ P N c) (matMul (matMul C T P M N) Z P N c) P c := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Q0 D0 Z P N N c)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left Z P N c (matEq_symm hRowFac.andE₂)
    exact matEq_trans q1 q2
  have hQ0DZint : Γ ⊢[PRAAx] integralRect p (matMul Q0 DZ P N c) P c :=
    integralRect_congr_matEq p _ _ P c hp (wellFormedRect_matMul _ _ _ _ _) hQ0DZeq hCTZ
  have hFiltFac := rowClearMat_universal_factor p DZ Q0 P N c hp hRowFac.andE₁ hQ0DZint
  have hCTeq : Γ ⊢[PRAAx] matEq (matMul C T P M N)
      (matMul Qmat (filteredRowBasis p T Z M N c) P N N) P N := by
    have t1 : Γ ⊢[PRAAx] _ := hRowFac.andE₂
    have t2 : Γ ⊢[PRAAx] _ := matMul_congr_left D0 P N N hFiltFac.andE₂
    have t3 : Γ ⊢[PRAAx] _ := matMul_assoc Qmat K0 D0 P N N N
    exact matEq_trans t1 (matEq_trans t2 t3)
  exact .andI hFiltFac.andE₁ hCTeq

/-- Lemma `lm:lem:rows` (minimality / lower bound): any `N` `p`-integral linear combinations
`C · T` whose auxiliary column pairings `(C · T) · Z` are `p`-integral and whose determinant is
nonzero certify full column rank and satisfy `t_p(T, Z) ≤ v_p(det(C · T))`. -/
theorem filteredRowCost_le_of_filtered_rows (p T Z C M N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (hC : Γ ⊢[PRAAx] integralRect p C N M)
    (hCTZ : Γ ⊢[PRAAx] integralRect p (matMul (matMul C T N M N) Z N N c) N c)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant (matMul C T N M N) N)) :
    Γ ⊢[PRAAx] hasFullColRank p T M N ⋏
      zle (filteredRowCost p T Z M N c) (value p (determinant (matMul C T N M N) N)) := by
  have hrank := fullColRank_of_witness p T C M N hp hNM hC hdet
  have hfac := filteredRowBasis_universal_factor p T Z C N M N c hp hNM hC hCTZ
  let D0 := rowBasis p T M N
  let Q0 := subMat (matMul C (ratSmithLinv p T M N) N M M) zero zero N N
  let Qmat := matMul (matMul Q0 (ratSmithLinv p (matMul D0 Z N N c) N c) N N N)
    (clearDiagInvMat p (matMul D0 Z N N c) N c N) N N N
  let Dfilt := filteredRowBasis p T Z M N c
  have hdetEq := rationalEq_trans (determinant_congr_matEq _ _ N hfac.andE₂)
    (determinant_matMul (Γ := Γ) Qmat Dfilt N)
  have hnzProd := nonzero_of_rationalEq hdet (rationalEq_symm hdetEq)
  have hnzQ : Γ ⊢[PRAAx] nonzero (determinant Qmat N) :=
    ((nonzero_multiply_iff (determinant Qmat N) (determinant Dfilt N)).iffMp hnzProd).andE₁
  have hDdet := filteredRowBasis_det_val p T Z M N c hp hNM hrank
  have hvm := value_multiply p (determinant Qmat N) (determinant Dfilt N) hp hnzQ hDdet.andE₁
  have hvc := congr_value p (determinant (matMul C T N M N) N)
    (multiply (determinant Qmat N) (determinant Dfilt N)) hp hvm.andE₁ hdetEq
  have hQnonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant Qmat N)) :=
    integral_nonnegative p Qmat N hp (integralMatrix_of_integralRect hfac.andE₁)
  have hsumLe := zle_add hQnonneg (zle_refl (filteredRowCost p T Z M N c))
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + filteredRowCost p T Z M N c)
      (filteredRowCost p T Z M N c) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add, ZT.toZ_ofNat]
    simp only [LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  have hR : Γ ⊢[PRAAx] ZT.eq (value p (determinant Qmat N) + filteredRowCost p T Z M N c)
      (value p (determinant (matMul C T N M N) N)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hDdet.andE₂
    have e2 := ZT.toZ_eq hvm.andE₂
    have e3 := ZT.toZ_eq hvc.andE₂
    rw [ZT.toZ_add] at e2 ⊢
    linear_combination -e1 - e2 - e3
  exact .andI hrank (zle_congr hL hR hsumLe)

/-- Lemma `lm:lem:rows` (exact valuation): any `ℤ_(p)`-basis of `L^Z(T)` has determinant valuation
equal to `t_p(T, Z)`. -/
theorem filteredRowCost_eq_of_basis (p T Z C Q' M N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le N M) (hC : Γ ⊢[PRAAx] integralRect p C N M)
    (hCTZ : Γ ⊢[PRAAx] integralRect p (matMul (matMul C T N M N) Z N N c) N c)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant (matMul C T N M N) N))
    (hQ' : Γ ⊢[PRAAx] integralRect p Q' N N)
    (hspan : Γ ⊢[PRAAx] matEq (filteredRowBasis p T Z M N c)
      (matMul Q' (matMul C T N M N) N N N) N N) :
    Γ ⊢[PRAAx] ZT.eq (value p (determinant (matMul C T N M N) N))
      (filteredRowCost p T Z M N c) := by
  have hlow := filteredRowCost_le_of_filtered_rows p T Z C M N c hp hNM hC hCTZ hdet
  let Dfilt := filteredRowBasis p T Z M N c
  have hDdet := filteredRowBasis_det_val p T Z M N c hp hNM hlow.andE₁
  have hdetEq := rationalEq_trans (determinant_congr_matEq _ _ N hspan)
    (determinant_matMul (Γ := Γ) Q' (matMul C T N M N) N)
  have hnzProd := nonzero_of_rationalEq hDdet.andE₁ (rationalEq_symm hdetEq)
  have hnzQ' : Γ ⊢[PRAAx] nonzero (determinant Q' N) :=
    ((nonzero_multiply_iff (determinant Q' N) (determinant (matMul C T N M N) N)).iffMp hnzProd).andE₁
  have hvm := value_multiply p (determinant Q' N) (determinant (matMul C T N M N) N)
    hp hnzQ' hdet
  have hvc := congr_value p (determinant Dfilt N)
    (multiply (determinant Q' N) (determinant (matMul C T N M N) N)) hp hvm.andE₁ hdetEq
  have hQnonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant Q' N)) :=
    integral_nonnegative p Q' N hp (integralMatrix_of_integralRect hQ')
  have hsumLe := zle_add hQnonneg (zle_refl (value p (determinant (matMul C T N M N) N)))
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + value p (determinant (matMul C T N M N) N))
      (value p (determinant (matMul C T N M N) N)) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add, ZT.toZ_ofNat]
    simp only [LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  have hR : Γ ⊢[PRAAx] ZT.eq (value p (determinant Q' N) + value p (determinant (matMul C T N M N) N))
      (filteredRowCost p T Z M N c) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hDdet.andE₂
    have e2 := ZT.toZ_eq hvm.andE₂
    have e3 := ZT.toZ_eq hvc.andE₂
    rw [ZT.toZ_add] at e2 ⊢
    linear_combination e1 - e2 - e3
  have hup := zle_congr hL hR hsumLe
  exact RationalPrimeValuationOrder.zle_antisymm hup hlow.andE₂

theorem filteredRowCost_antitone (p T1 T2 Z E M1 M2 N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le N M1) (hN2 : Γ ⊢[PRAAx] le N M2)
    (hE : Γ ⊢[PRAAx] integralRect p E M1 M2)
    (heq : Γ ⊢[PRAAx] matEq T1 (matMul E T2 M1 M2 N) M1 N)
    (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M1 N) :
    Γ ⊢[PRAAx] hasFullColRank p T2 M2 N ⋏
      zle (filteredRowCost p T2 Z M2 N c) (filteredRowCost p T1 Z M1 N c) := by
  let C1 := filteredRowBasisCoord p T1 Z M1 N c
  let C2 := matMul C1 E N M1 M2
  have hC1Int := filteredRowBasisCoord_integral p T1 Z M1 N c hp hN1
  have hC2Int : Γ ⊢[PRAAx] integralRect p C2 N M2 :=
    integralRect_matMul p C1 E N M1 M2 hp hC1Int hE
  have hC2T2eq : Γ ⊢[PRAAx] matEq (matMul C2 T2 N M2 N) (filteredRowBasis p T1 Z M1 N c) N N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_assoc C1 E T2 N M1 M2 N
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right C1 N M1 N (matEq_symm heq)
    have p3 : Γ ⊢[PRAAx] _ := matEq_symm (filteredRowBasis_eq_coord_T p T1 Z M1 N c)
    exact matEq_trans p1 (matEq_trans p2 p3)
  have hCTZeq : Γ ⊢[PRAAx] matEq (matMul (matMul C2 T2 N M2 N) Z N N c)
      (matMul (filteredRowBasis p T1 Z M1 N c) Z N N c) N c :=
    matMul_congr_left Z N N c hC2T2eq
  have hCTZint : Γ ⊢[PRAAx] integralRect p (matMul (matMul C2 T2 N M2 N) Z N N c) N c :=
    integralRect_congr_matEq p _ _ N c hp (wellFormedRect_matMul _ _ _ _ _) hCTZeq
      (filteredRowBasis_clears_aux p T1 Z M1 N c hp)
  have hdet1 := filteredRowBasis_det_val p T1 Z M1 N c hp hN1 hrank1
  have hdetEq := determinant_congr_matEq _ _ N hC2T2eq
  have hnz2 : Γ ⊢[PRAAx] nonzero (determinant (matMul C2 T2 N M2 N) N) :=
    nonzero_of_rationalEq hdet1.andE₁ hdetEq
  have hvc := congr_value p (determinant (matMul C2 T2 N M2 N) N)
    (determinant (filteredRowBasis p T1 Z M1 N c) N) hp hdet1.andE₁ hdetEq
  have hvalEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant (matMul C2 T2 N M2 N) N))
      (filteredRowCost p T1 Z M1 N c) :=
    ZT.derive ((ZT.toZ_eq hvc.andE₂).trans (ZT.toZ_eq hdet1.andE₂))
  have hbound := filteredRowCost_le_of_filtered_rows p T2 Z C2 M2 N c hp hN2 hC2Int hCTZint hnz2
  exact .andI hbound.andE₁ (zle_congr (.eqRefl _) hvalEq hbound.andE₂)

theorem filteredRowCost_vcat_le_top (p T1 T2 Z M1 M2 N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le N M1) (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M1 N) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat T1 T2 M1 M2 N) (M1 + M2) N ⋏
      zle (filteredRowCost p (vcatMat T1 T2 M1 M2 N) Z (M1 + M2) N c)
        (filteredRowCost p T1 Z M1 N c) :=
  filteredRowCost_antitone p T1 (vcatMat T1 T2 M1 M2 N) Z (rowEmbedTop M1 M2) M1 (M1 + M2) N c
    hp hN1 (le_trans hN1 (le_add_right M1 M2)) (rowEmbedTop_integral p M1 M2 hp)
    (matEq_symm (matMul_rowEmbedTop_vcat T1 T2 M1 M2 N)) hrank1

/-! ## Section 4: Theorem `lm:th:stack` — Primewise Determinant and Gram Floors -/

/-- `(u + c) × (u + c)` block-diagonal column transformation `diag(p^(-k) U, I_c)`. -/
def stackColTransform (p U u c : PTm n) (k : ZT n) : PTm n :=
  blockDiagMat (scaleMat (ratio p k.neg k.pos) U u u) (identityMat c) u c

@[simp] theorem subst_stackColTransform {l : ℕ} (σ : Fin n → PTm l)
    (p U u c : PTm n) (k : ZT n) :
    Syn.subst σ (stackColTransform p U u c k) =
      stackColTransform (Syn.subst σ p) (Syn.subst σ U) (Syn.subst σ u) (Syn.subst σ c)
        (ZT.subst σ k) := by
  simp only [stackColTransform, subst_blockDiagMat, subst_scaleMat, subst_ratio, subst_identityMat,
    ZT.subst]

theorem stack_transform_integral (p T Y Z U M u c : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hGain : Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p k.neg k.pos) (matMul (matMul T Y M (u + c) u) U M u u) M u) M u) :
    let N := u + c
    let B := hcatMat Y Z N u c
    let D := filteredRowBasis p T Z M N c
    let V := stackColTransform p U u c k
    Γ ⊢[PRAAx] integralMatrix p (product (product D B N) V N) N := by
  intro N B D V
  let s := ratio p k.neg k.pos
  let U' := scaleMat s U u u
  let C_f := filteredRowBasisCoord p T Z M N c
  have hCfInt : Γ ⊢[PRAAx] integralRect p C_f N M := filteredRowBasisCoord_integral p T Z M N c hp hNM
  have hCfT : Γ ⊢[PRAAx] matEq D (matMul C_f T N M N) N N := filteredRowBasis_eq_coord_T p T Z M N c
  have hLblockEq : Γ ⊢[PRAAx] matEq (matMul (matMul D Y N N u) U' N u u)
      (matMul C_f (scaleMat s (matMul (matMul T Y M N u) U M u u) M u) N M u) N u := by
    have p1 : Γ ⊢[PRAAx] _ := scaleMat_mul_left s (matMul D Y N N u) U N u u
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left U N u u (matMul_congr_left Y N N u hCfT)
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_left U N u u (matMul_assoc C_f T Y N M N u)
    have p4 : Γ ⊢[PRAAx] _ := matMul_assoc C_f (matMul T Y M N u) U N M u u
    have p5 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl s)
      (matEq_trans p2 (matEq_trans p3 p4))
    have p6 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_left s C_f (matMul (matMul T Y M N u) U M u u) N M u)
    exact matEq_trans p1 (matEq_trans p5 p6)
  have hLblockInt : Γ ⊢[PRAAx] integralRect p (matMul (matMul D Y N N u) U' N u u) N u :=
    integralRect_congr_matEq p _ _ N u hp (wellFormedRect_matMul _ _ _ _ _) hLblockEq
      (integralRect_matMul p C_f _ N M u hp hCfInt hGain)
  have hRblockInt : Γ ⊢[PRAAx] integralRect p (matMul (matMul D Z N N c) (identityMat c) N c c) N c :=
    integralRect_congr_matEq p _ _ N c hp (wellFormedRect_matMul _ _ _ _ _)
      (matMul_id_right (matMul D Z N N c) N c)
      (filteredRowBasis_clears_aux p T Z M N c hp)
  have hHcatInt := integralRect_hcatMat p
    (matMul (matMul D Y N N u) U' N u u)
    (matMul (matMul D Z N N c) (identityMat c) N c c) N u c hLblockInt hRblockInt
  have hDBVeq : Γ ⊢[PRAAx] matEq (matMul (matMul D B N N N) V N N N)
      (hcatMat (matMul (matMul D Y N N u) U' N u u)
        (matMul (matMul D Z N N c) (identityMat c) N c c) N u c) N N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left V N N N (matMul_hcat_right D Y Z N N u c)
    have q2 : Γ ⊢[PRAAx] _ := matMul_hcat_blockDiag (matMul D Y N N u) (matMul D Z N N c) U' (identityMat c) N u c
    exact matEq_trans q1 q2
  have hDBVint : Γ ⊢[PRAAx] integralRect p (matMul (matMul D B N N N) V N N N) N N :=
    integralRect_congr_matEq p _ _ N N hp (wellFormedRect_matMul _ _ _ _ _) hDBVeq hHcatInt
  exact integralMatrix_product_of_matMul p D B V N hp hDBVint

theorem stack_det_floor (p T Y Z U M u c : PTm n) (k e : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M) (hrank : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c)))
    (hU : Γ ⊢[PRAAx] nonzero (determinant U u))
    (he : Γ ⊢[PRAAx] zle (value p (determinant U u)) e)
    (hGain : Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p k.neg k.pos) (matMul (matMul T Y M (u + c) u) U M u u) M u) M u) :
    let N := u + c
    let B := hcatMat Y Z N u c
    Γ ⊢[PRAAx] zle (ZT.ofNat u * k - e - filteredRowCost p T Z M N c)
      (value p (determinant B N)) := by
  intro N B
  let D := filteredRowBasis p T Z M N c
  let V := stackColTransform p U u c k
  have hInt := stack_transform_integral p T Y Z U M u c k hp hNM hGain
  have hDval := filteredRowBasis_det_val p T Z M N c hp hNM hrank
  have hVval := determinant_blockDiag_scale_id_val p U u c k hp hU
  have hVle : Γ ⊢[PRAAx] zle (value p (determinant V N)) (e - ZT.ofNat u * k) := by
    have hsub := zle_add he (zle_refl (-(ZT.ofNat u * k)))
    have hL : Γ ⊢[PRAAx] ZT.eq (value p (determinant U u) + -(ZT.ofNat u * k))
        (value p (determinant V N)) := by
      refine ZT.derive ?_
      have eV := ZT.toZ_eq hVval.andE₂
      dsimp only [V, N, stackColTransform]
      rw [ZT.toZ_add, ZT.toZ_neg, eV, ZT.toZ_sub]
      ring
    have hR : Γ ⊢[PRAAx] ZT.eq (e + -(ZT.ofNat u * k)) (e - ZT.ofNat u * k) := by
      refine ZT.derive ?_
      rw [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub]
      ring
    exact zle_congr hL hR hsub
  exact two_sided_floor p D B V N (filteredRowCost p T Z M N c) e (ZT.ofNat u * k)
    hp hDval.andE₁ hB hVval.andE₁ hInt (zle_congr (.eqRefl _) hDval.andE₂ (zle_refl _)) hVle

theorem stack_gram_floor (p H T Y Z U M u c : PTm n) (g k e t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M) (hrank : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hH : Γ ⊢[PRAAx] nonzero (determinant H (u + c)))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c)))
    (hU : Γ ⊢[PRAAx] nonzero (determinant U u))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H (u + c))))
    (ht : Γ ⊢[PRAAx] zle (filteredRowCost p T Z M (u + c) c) t)
    (he : Γ ⊢[PRAAx] zle (value p (determinant U u)) e)
    (hGain : Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p k.neg k.pos) (matMul (matMul T Y M (u + c) u) U M u u) M u) M u) :
    let N := u + c
    let B := hcatMat Y Z N u c
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (ZT.ofNat u * k - e - t))
      (value p (determinant (gramMatrix H B N) N)) := by
  intro N B
  let D := filteredRowBasis p T Z M N c
  let V := stackColTransform p U u c k
  have hInt := stack_transform_integral p T Y Z U M u c k hp hNM hGain
  have hDval := filteredRowBasis_det_val p T Z M N c hp hNM hrank
  have hVval := determinant_blockDiag_scale_id_val p U u c k hp hU
  have hDle : Γ ⊢[PRAAx] zle (value p (determinant D N)) t :=
    zle_congr (ZT.derive (ZT.toZ_eq hDval.andE₂).symm) (ZT.derive rfl) ht
  have hVle : Γ ⊢[PRAAx] zle (value p (determinant V N)) (e - ZT.ofNat u * k) := by
    have hsub := zle_add he (zle_refl (-(ZT.ofNat u * k)))
    have hL : Γ ⊢[PRAAx] ZT.eq (value p (determinant U u) + -(ZT.ofNat u * k))
        (value p (determinant V N)) := by
      refine ZT.derive ?_
      have eV := ZT.toZ_eq hVval.andE₂
      dsimp only [V, N, stackColTransform]
      rw [ZT.toZ_add, ZT.toZ_neg, eV, ZT.toZ_sub]
      ring
    have hR : Γ ⊢[PRAAx] ZT.eq (e + -(ZT.ofNat u * k)) (e - ZT.ofNat u * k) := by
      refine ZT.derive ?_
      rw [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub]
      ring
    exact zle_congr hL hR hsub
  exact gram_matrix_floor p H D B V N g t e (ZT.ofNat u * k)
    hp hH hDval.andE₁ hB hVval.andE₁ hInt hg hDle hVle

#print axioms matMul_topRows
#print axioms matMul_zeroTail_eq_leftCols
#print axioms matMul_hcat_right
#print axioms matMul_hcat_blockDiag
#print axioms matMul_rowEmbedTop_vcat
#print axioms determinant_scaleMat_ratio_val
#print axioms determinant_blockDiag_scale_id_val
#print axioms integralMatrix_product_of_matMul
#print axioms rowBasis_span_eq
#print axioms rowBasis_det_val
#print axioms rowBasis_universal_factor
#print axioms rowLatticeVal_le_of_integral_comb
#print axioms rowLatticeVal_vcat_le_top
#print axioms auxClearCost_eq_clearCost_TZ
#print axioms filteredRowBasis_det_val
#print axioms filteredRowBasis_clears_aux
#print axioms filteredRowBasis_universal_factor
#print axioms filteredRowCost_le_of_filtered_rows
#print axioms filteredRowCost_eq_of_basis
#print axioms filteredRowCost_vcat_le_top
#print axioms stack_transform_integral
#print axioms stack_det_floor
#print axioms stack_gram_floor

end LeanProofs.IPRA.Analysis.RationalLocalLattice
