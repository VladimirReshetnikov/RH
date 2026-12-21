import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Core.IntegerBounds
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSmith

/-!
# `p`-Local Diagonal Inversion, Non-Integral Smith Reduction, and `GL_m(ℤ_(p))`

General `p`-local rational matrix inversion and denominator clearing outside `GRH/`:

- Section 1: Diagonal reciprocal matrix `diagInvMat`
  (`matMul_diag_diagInv_right/left`, `integralRect_diagInvMat`).
  Scalar multiplication and its determinant law come from `RationalMatrixScalingLaws`.
- Section 2: Denominator clearing `clearMatExp`/`clearMat` (`integralRect_clearMat`)
  and full `p`-local Smith Normal Form for arbitrary (not necessarily `p`-integral)
  rational matrices `ratSmithS`, `ratSmithL`, `ratSmithLinv`, `ratSmithR`,
  `ratSmithRinv`.
- Section 3: Explicit `p`-local matrix inversion (`localSmithInv`, `ratSmithInv`),
  constructive `GL_m(ℤ_(p))` unimodularity (`unimodular_of_det_val_zero`), and the
  Smith invariant-factor annihilator bound (`local_smith_inv_annihilator`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalLocalInversion

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_sequence subst_entry
  sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral subst_integral denominator_valuation_zero)
open RationalDivision
  (divide reciprocal reciprocal_guard reciprocal_nonzero multiply_reciprocal_right multiply_reciprocal_left
   multiply_one_left multiply_zero_left multiply_zero_right rationalEq_of_eq rationalEq_refl rationalEq_symm
   rationalEq_trans rationalEq_recode rationalEq_multiply_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra
  (subst_succ_eq_shift cell_congr matEq matEq_intro matEq_refl matEq_symm matEq_trans subst_matEq
   matMul matMul_congr_left subst_matMul integralRect integralRect_intro integralRect_at
   integralRect_congr_matEq integralRect_matMul integral_congr integral_zero subst_integralRect
   identityMat subst_identityMat identityMat_diag identityMat_off diagMat subst_diagMat diagMat_diag
   diagMat_off integralRect_diagMat matMul_diag_left matMul_diag_right unimodular subst_unimodular
   unimodular_det_unit)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeSumFloor (atLeast subst_atLeast scale_iff)
open RationalPrimeValuation (nonzero nonzero_right subst_nonzero value subst_value ratio subst_ratio
  value_ratio congr_value value_multiply)
open RationalPrimeValuationOrder
  (clearExp subst_clearExp clearExp_integral value_reciprocal atLeast_mono zle_refl zle_congr zle_add
   zle_neg not_nonzero_of_rationalEq_zero nonzero_of_rationalEq integral_divide_of_le)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (subst_numeratorOf subst_denominatorOf)
open RationalLocalSmith (minNat subst_minNat minNat_le_left minNat_le_right minNat_self
  smithS smithL smithLinv smithR smithRinv
  subst_smithS subst_smithL subst_smithLinv subst_smithR subst_smithRinv
  local_smith_unimodular_left local_smith_unimodular_right local_smith_integral
  local_smith_factorization local_smith_off_diag_zero local_smith_diag_div
  isDiagMat isDiagMat_at isDiagMat_intro isDiagMat_smithS
  diagValBody diagValSum subst_diagValSum
  nonzero_or_rationalEq_zero
  local_smith_square_nonzero_iff local_smith_square_det_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Diagonal reciprocal matrices -/

private def diagInvBody : PTm 2 :=
  reciprocal (cell (var 1) (var 0) (var 0))

/-- Vector of reciprocals of the diagonal entries of `S` for `i < m`. -/
def diagInvVec (S m : PTm n) : PTm n :=
  sequence diagInvBody m S

ipra_subst diagInvVec [subst_sequence]

theorem diagInvVec_at (S m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (diagInvVec S m) i ≐ reciprocal (cell S i i) := by
  have h := sequence_decode (x := S) diagInvBody hi
  simpa only [diagInvVec, diagInvBody, inst2, RationalDivision.subst_reciprocal, subst_cell,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Diagonal inverse matrix `diag(1/S[0,0], ..., 1/S[m-1,m-1])`. -/
def diagInvMat (S m : PTm n) : PTm n :=
  diagMat m (diagInvVec S m)

ipra_subst diagInvMat

theorem matMul_diag_diagInv_right (S m : PTm n)
    (hdiag : Γ ⊢[PRAAx] isDiagMat S m)
    (hnz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift S) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] matEq (matMul S (diagInvMat S m) m m m) (identityMat m) m m := by
  refine matEq_intro _ _ _ _ ?_
  let S₂ := Syn.shift (Syn.shift S)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hdiag₂ : Δ ⊢[PRAAx] isDiagMat S₂ m₂ := by
    simpa only [Δ, S₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      RationalLocalSmith.subst_isDiagMat, Syn.shift] using hdiag.shift.shift.wk.wk
  have hnz₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶
      nonzero (cell (Syn.shift S₂) (var 0) (var 0))) := by
    simpa only [Δ, S₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
      Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
      subst_succ_eq_shift] using hnz.shift.shift.wk.wk
  have hmul : Δ ⊢[PRAAx] _ := matMul_diag_right S₂ (diagInvVec S₂ m₂) m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hdv : Δ ⊢[PRAAx] entry (diagInvVec S₂ m₂) (var 0) ≐ reciprocal (cell S₂ (var 0) (var 0)) :=
    diagInvVec_at S₂ m₂ (var 0) Prf.hyp0
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · let Δe := (var 1 ≐ var 0) :: Δ
    have hnzJ : Δe ⊢[PRAAx] nonzero (cell S₂ (var 0) (var 0)) := by
      have hallE : Δe ⊢[PRAAx] lt (var 0) m₂ ⟶ nonzero (cell S₂ (var 0) (var 0)) := by
        simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift] using (hnz₂.wk : Δe ⊢[PRAAx] _).allE (var 0)
      exact Prf.impE hallE Prf.hyp0.wk
    have hS : Δe ⊢[PRAAx] cell S₂ (var 1) (var 0) ≐ cell S₂ (var 0) (var 0) :=
      cell_congr (.eqRefl S₂) Prf.hyp0 (.eqRefl (var 0))
    have hprod : Δe ⊢[PRAAx] multiply (cell S₂ (var 1) (var 0)) (entry (diagInvVec S₂ m₂) (var 0)) ≐ scalarOne :=
      (multiply_congr hS hdv.wk).eqTrans (multiply_reciprocal_right _ hnzJ)
    have hid : Δe ⊢[PRAAx] cell (identityMat m₂) (var 1) (var 0) ≐ scalarOne :=
      identityMat_diag m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
    have hres := rationalEq_trans hmul.wk (rationalEq_of_eq (hprod.eqTrans hid.eqSymm))
    simpa only [Δe, Δ, S₂, m₂, Syn.shift, subst_matMul, diagInvMat, subst_diagMat, subst_diagInvVec, subst_identityMat] using hres
  · let Δn := neg (var 1 ≐ var 0) :: Δ
    have hS0 : Δn ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0)) scalarZero :=
      isDiagMat_at hdiag₂.wk Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
    have hm0 := rationalEq_multiply_congr hS0 (rationalEq_refl (entry (diagInvVec S₂ m₂) (var 0)))
    have hid : Δn ⊢[PRAAx] cell (identityMat m₂) (var 1) (var 0) ≐ scalarZero :=
      identityMat_off m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
    have hres := rationalEq_trans hmul.wk
      (rationalEq_trans hm0 (rationalEq_of_eq ((multiply_zero_left _).eqTrans hid.eqSymm)))
    simpa only [Δn, Δ, S₂, m₂, Syn.shift, subst_matMul, diagInvMat, subst_diagMat, subst_diagInvVec, subst_identityMat] using hres

theorem matMul_diag_diagInv_left (S m : PTm n)
    (hdiag : Γ ⊢[PRAAx] isDiagMat S m)
    (hnz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift S) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] matEq (matMul (diagInvMat S m) S m m m) (identityMat m) m m := by
  refine matEq_intro _ _ _ _ ?_
  let S₂ := Syn.shift (Syn.shift S)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hdiag₂ : Δ ⊢[PRAAx] isDiagMat S₂ m₂ := by
    simpa only [Δ, S₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      RationalLocalSmith.subst_isDiagMat, Syn.shift] using hdiag.shift.shift.wk.wk
  have hnz₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶
      nonzero (cell (Syn.shift S₂) (var 0) (var 0))) := by
    simpa only [Δ, S₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
      Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
      subst_succ_eq_shift] using hnz.shift.shift.wk.wk
  have hmul : Δ ⊢[PRAAx] _ := matMul_diag_left (diagInvVec S₂ m₂) S₂ m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hdv : Δ ⊢[PRAAx] entry (diagInvVec S₂ m₂) (var 1) ≐ reciprocal (cell S₂ (var 1) (var 1)) :=
    diagInvVec_at S₂ m₂ (var 1) Prf.hyp1
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · let Δe := (var 1 ≐ var 0) :: Δ
    have hnzI : Δe ⊢[PRAAx] nonzero (cell S₂ (var 1) (var 1)) := by
      have hallE : Δe ⊢[PRAAx] lt (var 1) m₂ ⟶ nonzero (cell S₂ (var 1) (var 1)) := by
        simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift] using (hnz₂.wk : Δe ⊢[PRAAx] _).allE (var 1)
      exact Prf.impE hallE Prf.hyp1.wk
    have hS : Δe ⊢[PRAAx] cell S₂ (var 1) (var 0) ≐ cell S₂ (var 1) (var 1) :=
      cell_congr (.eqRefl S₂) (.eqRefl (var 1)) Prf.hyp0.eqSymm
    have hprod : Δe ⊢[PRAAx] multiply (entry (diagInvVec S₂ m₂) (var 1)) (cell S₂ (var 1) (var 0)) ≐ scalarOne :=
      (multiply_congr hdv.wk hS).eqTrans (multiply_reciprocal_left _ hnzI)
    have hid : Δe ⊢[PRAAx] cell (identityMat m₂) (var 1) (var 0) ≐ scalarOne :=
      identityMat_diag m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
    have hres := rationalEq_trans hmul.wk (rationalEq_of_eq (hprod.eqTrans hid.eqSymm))
    simpa only [Δe, Δ, S₂, m₂, Syn.shift, subst_matMul, diagInvMat, subst_diagMat, subst_diagInvVec, subst_identityMat] using hres
  · let Δn := neg (var 1 ≐ var 0) :: Δ
    have hS0 : Δn ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0)) scalarZero :=
      isDiagMat_at hdiag₂.wk Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
    have hm0 := rationalEq_multiply_congr (rationalEq_refl (entry (diagInvVec S₂ m₂) (var 1))) hS0
    have hid : Δn ⊢[PRAAx] cell (identityMat m₂) (var 1) (var 0) ≐ scalarZero :=
      identityMat_off m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
    have hres := rationalEq_trans hmul.wk
      (rationalEq_trans hm0 (rationalEq_of_eq ((multiply_zero_right _).eqTrans hid.eqSymm)))
    simpa only [Δn, Δ, S₂, m₂, Syn.shift, subst_matMul, diagInvMat, subst_diagMat, subst_diagInvVec, subst_identityMat] using hres

theorem integralRect_diagInvMat (p S m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hunit : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift S) (var 0) (var 0)) ⋏
        zle (value (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0))) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] integralRect p (diagInvMat S m) m m := by
  refine integralRect_diagMat p m (diagInvVec S m) hp (.allI (.impI ?_))
  let p₁ := Syn.shift p
  let S₁ := Syn.shift S
  let m₁ := Syn.shift m
  let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk
  have hu : Δ ⊢[PRAAx] nonzero (cell S₁ (var 0) (var 0)) ⋏
      zle (value p₁ (cell S₁ (var 0) (var 0))) (ZT.ofNat zero) := by
    have h1 : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶ nonzero (cell S₁ (var 0) (var 0)) ⋏
        zle (value p₁ (cell S₁ (var 0) (var 0))) (ZT.ofNat zero) := by
      simpa only [Δ, p₁, S₁, m₁, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_and,
        subst_lt, subst_nonzero, ZT.subst_zle, subst_value, subst_cell, ZT.subst_ofNat,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift, Syn.inst_zero,
        Syn.subst_inst_shift] using (hunit.shift.wk : Δ ⊢[PRAAx] _).allE (var 0)
    exact Prf.impE h1 Prf.hyp0
  have hv := value_reciprocal p₁ (cell S₁ (var 0) (var 0)) hp₁ hu.andE₁
  have hnonneg : Δ ⊢[PRAAx] nonzero (reciprocal (cell S₁ (var 0) (var 0))) ⟶
      zle (ZT.ofNat zero) (value p₁ (reciprocal (cell S₁ (var 0) (var 0)))) := by
    refine .impI ?_
    have hzneg := zle_neg (hu.andE₂.wk : (nonzero (reciprocal (cell S₁ (var 0) (var 0))) :: Δ) ⊢[PRAAx] _)
    exact zle_congr (ZT.derive (by simp [ZT.toZ_ofNat, ZT.toZ_neg, Q.mk_zero])) hv.andE₂.wk.eqSymm hzneg
  have hint : Δ ⊢[PRAAx] integral p₁ (reciprocal (cell S₁ (var 0) (var 0))) :=
    integral_of_nonnegative p₁ (reciprocal (cell S₁ (var 0) (var 0))) hp₁ (reciprocal_guard _) hnonneg
  have hres := integral_congr (.eqRefl p₁) (diagInvVec_at S₁ m₁ (var 0) Prf.hyp0).eqSymm hint
  simpa only [Δ, p₁, S₁, m₁, Syn.shift, subst_entry, subst_diagInvVec] using hres

/-! ## Section 2: Denominator clearing and general non-integral `p`-local Smith Normal Form -/

private def clearRowBody : PTm 2 :=
  clearExp (fstT (var 1)) (cell (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

/-- Sum of minimal clearing exponents across row `i` up to column `N`. -/
def clearRowExp (p A N i : PTm n) : PTm n :=
  ap2 (sumF clearRowBody) N (pairT p (pairT A i))

ipra_subst clearRowExp [subst_ap2, subst_pairT]

private def clearMatBody : PTm 2 :=
  clearRowExp (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Global nonnegative `p`-exponent clearing all entries `(i, j)` (`i < M`, `j < N`) of `A`. -/
def clearMatExp (p A M N : PTm n) : PTm n :=
  ap2 (sumF clearMatBody) M (pairT p (pairT A N))

ipra_subst clearMatExp [subst_ap2, subst_pairT]

theorem clearMatExp_ge (p A M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (clearExp p (cell A i j)) (clearMatExp p A M N) := by
  have h1 := sum_term_le clearRowBody (x := pairT p (pairT A i)) hj
  have h1' : Γ ⊢[PRAAx] le (clearExp p (cell A i j)) (clearRowExp p A N i) := by
    have hinst : Γ ⊢[PRAAx] inst2 clearRowBody j (pairT p (pairT A i)) ≐ clearExp p (cell A i j) := by
      simp only [clearRowBody, inst2, subst_clearExp, subst_cell, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hp' : Γ ⊢[PRAAx] _ := fst_pair p (pairT A i)
      have hA' : Γ ⊢[PRAAx] _ := (congrFst (snd_pair p (pairT A i))).eqTrans (fst_pair A i)
      have hi' : Γ ⊢[PRAAx] _ := (congrSnd (snd_pair p (pairT A i))).eqTrans (snd_pair A i)
      ipra_congr (clearExp (var 0) (cell (var 1) (var 2) (var 3)) : PTm 4)
        with [hp', hA', hi', (.eqRefl j : Γ ⊢[PRAAx] _)]
        using [subst_clearExp, subst_cell]
    exact le_congr hinst (.eqRefl _) h1
  have h2 := sum_term_le clearMatBody (x := pairT p (pairT A N)) hi
  have h2' : Γ ⊢[PRAAx] le (clearRowExp p A N i) (clearMatExp p A M N) := by
    have hinst : Γ ⊢[PRAAx] inst2 clearMatBody i (pairT p (pairT A N)) ≐ clearRowExp p A N i := by
      simp only [clearMatBody, inst2, subst_clearRowExp, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hp' : Γ ⊢[PRAAx] _ := fst_pair p (pairT A N)
      have hA' : Γ ⊢[PRAAx] _ := (congrFst (snd_pair p (pairT A N))).eqTrans (fst_pair A N)
      have hN' : Γ ⊢[PRAAx] _ := (congrSnd (snd_pair p (pairT A N))).eqTrans (snd_pair A N)
      ipra_congr (clearRowExp (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [hp', hA', hN', (.eqRefl i : Γ ⊢[PRAAx] _)]
        using [subst_clearRowExp]
    exact le_congr hinst (.eqRefl _) h2
  exact le_trans h1' h2'

/-- Rational scaling factor `p^(clearMatExp p A M N)` that makes `A` `p`-integral. -/
def clearMatScale (p A M N : PTm n) : PTm n :=
  ratio p (clearMatExp p A M N) zero

/-- Cleared `p`-integral matrix `clearMatScale p A M N · A`. -/
def clearMat (p A M N : PTm n) : PTm n :=
  scaleMat (clearMatScale p A M N) A M N

ipra_subst clearMatScale [subst_ratio]
ipra_subst clearMat

theorem integralRect_clearMat (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (clearMat p A M N) M N := by
  refine integralRect_intro p (clearMat p A M N) M N ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hcint := clearExp_integral p₂ (cell A₂ (var 1) (var 0)) hp₂
  have hbound : Δ ⊢[PRAAx] atLeast p₂ ⟨zero, clearExp p₂ (cell A₂ (var 1) (var 0))⟩
      (cell A₂ (var 1) (var 0)) :=
    (scale_iff p₂ (cell A₂ (var 1) (var 0)) ⟨zero, clearExp p₂ (cell A₂ (var 1) (var 0))⟩ hp₂).iffMpr hcint
  have hge : Δ ⊢[PRAAx] _ := clearMatExp_ge p₂ A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hzle : Δ ⊢[PRAAx] zle ⟨zero, clearMatExp p₂ A₂ M₂ N₂⟩ ⟨zero, clearExp p₂ (cell A₂ (var 1) (var 0))⟩ :=
    le_congr (zero_add _).eqSymm (zero_add _).eqSymm hge
  have hm := (scale_iff p₂ (cell A₂ (var 1) (var 0)) ⟨zero, clearMatExp p₂ A₂ M₂ N₂⟩ hp₂).iffMp
    (atLeast_mono hzle hbound)
  have hcell : Δ ⊢[PRAAx] _ := scaleMat_at (clearMatScale p₂ A₂ M₂ N₂) A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hres := integral_congr (.eqRefl p₂) hcell.eqSymm hm
  simpa only [Δ, p₂, A₂, M₂, N₂, Syn.shift, clearMat, subst_scaleMat, subst_clearMatScale] using hres

def ratSmithL (p A M N : PTm n) : PTm n := smithL p (clearMat p A M N) M N
def ratSmithLinv (p A M N : PTm n) : PTm n := smithLinv p (clearMat p A M N) M N
def ratSmithR (p A M N : PTm n) : PTm n := smithR p (clearMat p A M N) M N
def ratSmithRinv (p A M N : PTm n) : PTm n := smithRinv p (clearMat p A M N) M N
def ratSmithS (p A M N : PTm n) : PTm n :=
  scaleMat (reciprocal (clearMatScale p A M N)) (smithS p (clearMat p A M N) M N) M N

ipra_subst ratSmithL
ipra_subst ratSmithLinv
ipra_subst ratSmithR
ipra_subst ratSmithRinv
ipra_subst ratSmithS [RationalDivision.subst_reciprocal]

theorem rat_local_smith_unimodular_left (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] unimodular p (ratSmithL p A M N) (ratSmithLinv p A M N) M :=
  local_smith_unimodular_left p (clearMat p A M N) M N hp (integralRect_clearMat p A M N hp)

theorem rat_local_smith_unimodular_right (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] unimodular p (ratSmithR p A M N) (ratSmithRinv p A M N) N :=
  local_smith_unimodular_right p (clearMat p A M N) M N hp (integralRect_clearMat p A M N hp)

theorem rat_local_smith_factorization (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (ratSmithS p A M N)
      (matMul (matMul (ratSmithL p A M N) A M M N) (ratSmithR p A M N) M N N) M N := by
  let s := clearMatScale p A M N
  let sinv := reciprocal s
  let A' := clearMat p A M N
  let L := ratSmithL p A M N
  let R := ratSmithR p A M N
  let S' := smithS p A' M N
  have hclr := local_smith_factorization p A' M N hp (integralRect_clearMat p A M N hp)
  have h1 := scaleMat_congr_matEq (rationalEq_refl sinv) hclr
  have h2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl sinv)
    (matMul_congr_left R M N N (scaleMat_mul_left s L A M M N))
  have h3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl sinv)
    (scaleMat_mul_right s (matMul L A M M N) R M N N)
  have h4 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat sinv s (matMul (matMul L A M M N) R M N N) M N
  have hsnz : Γ ⊢[PRAAx] nonzero s := (value_ratio p (clearMatExp p A M N) zero hp).andE₁
  have h5 := scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_left s hsnz))
    (matEq_refl (matMul (matMul L A M M N) R M N N) M N)
  have h6 : Γ ⊢[PRAAx] _ := scaleMat_one (matMul (matMul L A M M N) R M N N) M N
  exact ipra_chain matEq_trans [h1, h2, h3, h4, h5, h6]

theorem rat_local_smith_off_diag_zero (p A M N i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell (ratSmithS p A M N) i j) scalarZero := by
  have hz := local_smith_off_diag_zero p (clearMat p A M N) M N i j hp
    (integralRect_clearMat p A M N hp) hi hj hne
  have hcell := scaleMat_at (reciprocal (clearMatScale p A M N))
    (smithS p (clearMat p A M N) M N) M N i j hi hj
  have hm := rationalEq_multiply_congr (rationalEq_refl (reciprocal (clearMatScale p A M N))) hz
  exact rationalEq_trans (rationalEq_of_eq hcell) (rationalEq_trans hm (rationalEq_of_eq (multiply_zero_right _)))

theorem isDiagMat_ratSmithS (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] isDiagMat (ratSmithS p A m m) m := by
  refine isDiagMat_intro (ratSmithS p A m m) m ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk
  have res := rat_local_smith_off_diag_zero p₂ A₂ m₂ m₂ (var 1) (var 0) hp₂ Prf.hyp1.wk Prf.hyp1 Prf.hyp0
  simpa only [Δ, p₂, A₂, m₂, Syn.shift, subst_ratSmithS] using res

theorem rat_local_smith_diag_div (p A M N t i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] lt t (minNat M N)) (hi : Γ ⊢[PRAAx] lt i (minNat M N))
    (hti : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] atLeast p (value p (cell (ratSmithS p A M N) t t)) (cell (ratSmithS p A M N) i i) ⋏
      (rationalEq (cell (ratSmithS p A M N) t t) scalarZero ⟶
        rationalEq (cell (ratSmithS p A M N) i i) scalarZero) := by
  let A' := clearMat p A M N
  let S' := smithS p A' M N
  let S := ratSmithS p A M N
  let c := reciprocal (clearMatScale p A M N)
  have hsnz : Γ ⊢[PRAAx] nonzero (clearMatScale p A M N) :=
    (value_ratio p (clearMatExp p A M N) zero hp).andE₁
  have hcnz : Γ ⊢[PRAAx] nonzero c := reciprocal_nonzero _ hsnz
  have hdiv := local_smith_diag_div p A' M N t i hp (integralRect_clearMat p A M N hp) ht hi hti
  have htM := lt_of_lt_of_le ht (minNat_le_left M N)
  have htN := lt_of_lt_of_le ht (minNat_le_right M N)
  have hiM := lt_of_lt_of_le hi (minNat_le_left M N)
  have hiN := lt_of_lt_of_le hi (minNat_le_right M N)
  have hct : Γ ⊢[PRAAx] cell S t t ≐ multiply c (cell S' t t) := scaleMat_at c S' M N t t htM htN
  have hci : Γ ⊢[PRAAx] cell S i i ≐ multiply c (cell S' i i) := scaleMat_at c S' M N i i hiM hiN
  have hzeroBranch : Γ ⊢[PRAAx] rationalEq (cell S t t) scalarZero ⟶ rationalEq (cell S i i) scalarZero := by
    refine .impI ?_
    let Δz := rationalEq (cell S t t) scalarZero :: Γ
    have hmul0 := rationalEq_multiply_congr (rationalEq_refl (clearMatScale p A M N))
      (rationalEq_trans (rationalEq_of_eq hct.wk.eqSymm) (Prf.hyp0 : Δz ⊢[PRAAx] _))
    have hrec : Δz ⊢[PRAAx] _ := multiply_congr (.eqRefl (clearMatScale p A M N)) hct.wk
    have hass : Δz ⊢[PRAAx] _ := (multiply_associative (clearMatScale p A M N) c (cell S' t t)).eqSymm
    have hcan : Δz ⊢[PRAAx] _ := multiply_congr (multiply_reciprocal_right _ hsnz.wk) (.eqRefl (cell S' t t))
    have hid : Δz ⊢[PRAAx] _ := (multiply_one_left (Γ := Δz) (cell S' t t)).eqSymm.eqTrans (hcan.eqSymm.eqTrans (hass.eqSymm.eqTrans hrec.eqSymm))
    have ht' : Δz ⊢[PRAAx] rationalEq (cell S' t t) scalarZero :=
      ipra_chain rationalEq_trans [rationalEq_symm (rationalEq_recode _), rationalEq_of_eq hid,
        rationalEq_multiply_congr (rationalEq_refl (clearMatScale p A M N)) Prf.hyp0,
        rationalEq_of_eq (multiply_zero_right _)]
    have hi' : Δz ⊢[PRAAx] rationalEq (cell S' i i) scalarZero := .impE hdiv.andE₂.wk ht'
    exact ipra_chain rationalEq_trans [rationalEq_of_eq hci.wk,
      rationalEq_multiply_congr (rationalEq_refl c) hi', rationalEq_of_eq (multiply_zero_right _)]
  refine .andI (.impI ?_) hzeroBranch
  let Δnz := nonzero (cell S i i) :: Γ
  have hnzi' : Δnz ⊢[PRAAx] nonzero (cell S' i i) :=
    nonzero_right (nonzero_of_rationalEq Prf.hyp0 (rationalEq_of_eq hci.wk.eqSymm))
  have hnzt : Δnz ⊢[PRAAx] nonzero (cell S t t) := by
    refine .orE (nonzero_or_rationalEq_zero (cell S t t)) Prf.hyp0 ?_
    exact not_nonzero_of_rationalEq_zero
      (.impE (hzeroBranch.wk.wk : (rationalEq (cell S t t) scalarZero :: Δnz) ⊢[PRAAx] _) Prf.hyp0) Prf.hyp1
  have hnzt' : Δnz ⊢[PRAAx] nonzero (cell S' t t) :=
    nonzero_right (nonzero_of_rationalEq hnzt (rationalEq_of_eq hct.wk.eqSymm))
  have hle' : Δnz ⊢[PRAAx] zle (value p (cell S' t t)) (value p (cell S' i i)) :=
    .impE hdiv.andE₁.wk hnzi'
  have hvt := value_multiply p c (cell S' t t) hp.wk hcnz.wk hnzt'
  have hvi := value_multiply p c (cell S' i i) hp.wk hcnz.wk hnzi'
  have hctv := congr_value p (cell S t t) (multiply c (cell S' t t)) hp.wk hvt.andE₁ (rationalEq_of_eq hct.wk)
  have hciv := congr_value p (cell S i i) (multiply c (cell S' i i)) hp.wk hvi.andE₁ (rationalEq_of_eq hci.wk)
  refine zle_congr ?_ ?_ (zle_add (zle_refl (value p c)) hle')
  · exact ZT.derive (Γ := Δnz) ((ZT.toZ_eq hctv.andE₂).trans (ZT.toZ_eq hvt.andE₂)).symm
  · exact ZT.derive (Γ := Δnz) ((ZT.toZ_eq hciv.andE₂).trans (ZT.toZ_eq hvi.andE₂)).symm

theorem rat_local_smith_square_det_eq (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rationalEq (determinant (ratSmithS p A m m) m)
      (multiply (multiply (determinant (ratSmithL p A m m) m) (determinant A m))
        (determinant (ratSmithR p A m m) m)) := by
  exact RationalLocalSmith.determinant_of_two_sided_factorization (rat_local_smith_factorization p A m m hp)

theorem rat_local_smith_square_nonzero_iff (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (nonzero (determinant A m))
      (.all (lt (var 0) (Syn.shift m) ⟶
        nonzero (cell (Syn.shift (ratSmithS p A m m)) (var 0) (var 0)))) := by
  have hl := unimodular_det_unit p _ _ m hp (rat_local_smith_unimodular_left p A m m hp)
  have hr := unimodular_det_unit p _ _ m hp (rat_local_smith_unimodular_right p A m m hp)
  exact RationalLocalSmith.nonzero_iff_of_diagonal_factorization (rat_local_smith_square_det_eq p A m hp)
    (isDiagMat_ratSmithS p A m hp) hl.andE₁ hr.andE₁

theorem rat_local_smith_square_det_val (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdetA : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] nonzero (determinant (ratSmithS p A m m) m) ⋏
      ZT.eq (value p (determinant A m)) (diagValSum p (ratSmithS p A m m) m) := by
  have hl := unimodular_det_unit p _ _ m hp (rat_local_smith_unimodular_left p A m m hp)
  have hr := unimodular_det_unit p _ _ m hp (rat_local_smith_unimodular_right p A m m hp)
  exact RationalLocalSmith.value_of_diagonal_factorization hp (rat_local_smith_square_det_eq p A m hp)
    (isDiagMat_ratSmithS p A m hp) hl hr hdetA

/-! ## Section 3: Explicit `p`-local inversion, `GL_m(ℤ_(p))`, and annihilator bound -/

/-- Explicit inverse of a `p`-integral matrix via Smith factorization: `R · S⁻¹ · L`. -/
def localSmithInv (p A m : PTm n) : PTm n :=
  matMul (matMul (smithR p A m m) (diagInvMat (smithS p A m m) m) m m m) (smithL p A m m) m m m

/-- Explicit inverse of an arbitrary invertible rational matrix via cleared Smith factorization. -/
def ratSmithInv (p A m : PTm n) : PTm n :=
  matMul (matMul (ratSmithR p A m m) (diagInvMat (ratSmithS p A m m) m) m m m) (ratSmithL p A m m) m m m

ipra_subst localSmithInv [subst_matMul]
ipra_subst ratSmithInv [subst_matMul]

private theorem mat_inv_of_smith_factor (A S L Linv R Rinv m : PTm n)
    (hLL : Γ ⊢[PRAAx] matEq (matMul L Linv m m m) (identityMat m) m m)
    (hLinvL : Γ ⊢[PRAAx] matEq (matMul Linv L m m m) (identityMat m) m m)
    (hRR : Γ ⊢[PRAAx] matEq (matMul R Rinv m m m) (identityMat m) m m)
    (hRinvR : Γ ⊢[PRAAx] matEq (matMul Rinv R m m m) (identityMat m) m m)
    (hfac : Γ ⊢[PRAAx] matEq S (matMul (matMul L A m m m) R m m m) m m)
    (hdiag : Γ ⊢[PRAAx] isDiagMat S m)
    (hnz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift S) (var 0) (var 0)))) :
    let B := matMul (matMul R (diagInvMat S m) m m m) L m m m
    Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m ⋏
      matEq (matMul B A m m m) (identityMat m) m m := by
  intro B
  have hAR : Γ ⊢[PRAAx] matEq A (matMul (matMul Linv S m m m) Rinv m m m) m m := by
    ipra_mat_mul [hfac, hLinvL, hRR]
  dsimp only [B]
  refine .andI ?_ ?_
  · ipra_mat_mul [hAR, hRinvR, matMul_diag_diagInv_right S m hdiag hnz, hLinvL]
  · ipra_mat_mul [hAR, hLL, matMul_diag_diagInv_left S m hdiag hnz, hRR]

theorem localSmithInv_mul_right (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul A (localSmithInv p A m) m m m) (identityMat m) m m :=
  (mat_inv_of_smith_factor A (smithS p A m m) (smithL p A m m) (smithLinv p A m m)
    (smithR p A m m) (smithRinv p A m m) m
    (local_smith_unimodular_left p A m m hp hA).andE₂.andE₂.andE₁
    (local_smith_unimodular_left p A m m hp hA).andE₂.andE₂.andE₂
    (local_smith_unimodular_right p A m m hp hA).andE₂.andE₂.andE₁
    (local_smith_unimodular_right p A m m hp hA).andE₂.andE₂.andE₂
    (local_smith_factorization p A m m hp hA)
    (isDiagMat_smithS p A m hp hA)
    ((local_smith_square_nonzero_iff p A m hp hA).iffMp hdet)).andE₁

theorem localSmithInv_mul_left (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul (localSmithInv p A m) A m m m) (identityMat m) m m :=
  (mat_inv_of_smith_factor A (smithS p A m m) (smithL p A m m) (smithLinv p A m m)
    (smithR p A m m) (smithRinv p A m m) m
    (local_smith_unimodular_left p A m m hp hA).andE₂.andE₂.andE₁
    (local_smith_unimodular_left p A m m hp hA).andE₂.andE₂.andE₂
    (local_smith_unimodular_right p A m m hp hA).andE₂.andE₂.andE₁
    (local_smith_unimodular_right p A m m hp hA).andE₂.andE₂.andE₂
    (local_smith_factorization p A m m hp hA)
    (isDiagMat_smithS p A m hp hA)
    ((local_smith_square_nonzero_iff p A m hp hA).iffMp hdet)).andE₂

theorem ratSmithInv_mul_right (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul A (ratSmithInv p A m) m m m) (identityMat m) m m :=
  (mat_inv_of_smith_factor A (ratSmithS p A m m) (ratSmithL p A m m) (ratSmithLinv p A m m)
    (ratSmithR p A m m) (ratSmithRinv p A m m) m
    (rat_local_smith_unimodular_left p A m m hp).andE₂.andE₂.andE₁
    (rat_local_smith_unimodular_left p A m m hp).andE₂.andE₂.andE₂
    (rat_local_smith_unimodular_right p A m m hp).andE₂.andE₂.andE₁
    (rat_local_smith_unimodular_right p A m m hp).andE₂.andE₂.andE₂
    (rat_local_smith_factorization p A m m hp)
    (isDiagMat_ratSmithS p A m hp)
    ((rat_local_smith_square_nonzero_iff p A m hp).iffMp hdet)).andE₁

theorem ratSmithInv_mul_left (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul (ratSmithInv p A m) A m m m) (identityMat m) m m :=
  (mat_inv_of_smith_factor A (ratSmithS p A m m) (ratSmithL p A m m) (ratSmithLinv p A m m)
    (ratSmithR p A m m) (ratSmithRinv p A m m) m
    (rat_local_smith_unimodular_left p A m m hp).andE₂.andE₂.andE₁
    (rat_local_smith_unimodular_left p A m m hp).andE₂.andE₂.andE₂
    (rat_local_smith_unimodular_right p A m m hp).andE₂.andE₂.andE₁
    (rat_local_smith_unimodular_right p A m m hp).andE₂.andE₂.andE₂
    (rat_local_smith_factorization p A m m hp)
    (isDiagMat_ratSmithS p A m hp)
    ((rat_local_smith_square_nonzero_iff p A m hp).iffMp hdet)).andE₂

/-- Constructive `GL_m(ℤ_(p))` theorem: any `p`-integral `m × m` matrix whose determinant has
`v_p(det A) = 0` is unimodular with explicit `p`-integral inverse `localSmithInv p A m`. -/
theorem unimodular_of_det_val_zero (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A m))
    (hval : Γ ⊢[PRAAx] ZT.eq (value p (determinant A m)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] unimodular p A (localSmithInv p A m) m := by
  let S := smithS p A m m
  let L := smithL p A m m
  let R := smithR p A m m
  have hdv := (local_smith_square_det_val p A m hp hA hdet).andE₂
  have hsum0 : Γ ⊢[PRAAx] ZT.eq (diagValSum p S m) (ZT.ofNat zero) := by
    apply ZT.derive
    exact (ZT.toZ_eq hdv).symm.trans (ZT.toZ_eq hval)
  have hS_int := local_smith_integral p A m m hp hA
  have hS_nz := (local_smith_square_nonzero_iff p A m hp hA).iffMp hdet
  have hneg0 : Γ ⊢[PRAAx] (diagValSum p S m).neg ≐ zero := by
    refine sum_zero_of_bounded diagValBody.neg (pairT p S) m (.allI (.impI ?_))
    let p₁ := Syn.shift p
    let S₁ := Syn.shift S
    let m₁ := Syn.shift m
    let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk
    have hSi : Δ ⊢[PRAAx] integralRect p₁ S₁ m₁ m₁ := by
      simpa only [Δ, p₁, S₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hS_int.shift.wk
    have hltm : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
    have hdzero := denominator_valuation_zero p₁ (cell S₁ (var 0) (var 0)) hp₁
      (integralRect_at hSi hltm hltm)
    have hcongr : Δ ⊢[PRAAx] inst2 diagValBody.neg (var 0) (pairT p₁ S₁) ≐
        (value p₁ (cell S₁ (var 0) (var 0))).neg := by
      simp only [diagValBody, inst2, subst_denominatorOf,
        AnalyticNumberTheory.FactorVector.subst_val, subst_cell, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      ipra_congr ((value (var 0) (cell (var 1) (var 2) (var 2))).neg : PTm 3)
        with [(fst_pair p₁ S₁ : Δ ⊢[PRAAx] _), (snd_pair p₁ S₁ : Δ ⊢[PRAAx] _),
          (.eqRefl (var 0) : Δ ⊢[PRAAx] _)]
        using [subst_denominatorOf, AnalyticNumberTheory.FactorVector.subst_val, subst_cell]
    simpa only [Δ, p₁, S₁, m₁, Syn.shift, subst_pairT] using hcongr.eqTrans hdzero
  have hpos0 : Γ ⊢[PRAAx] (diagValSum p S m).pos ≐ zero := by
    have h1 : Γ ⊢[PRAAx] (diagValSum p S m).pos + zero ≐ zero + (diagValSum p S m).neg := hsum0
    exact (add_zero _).eqSymm.eqTrans (h1.eqTrans ((zero_add _).eqTrans hneg0))
  have hunit : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift S) (var 0) (var 0)) ⋏
        zle (value (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0))) (ZT.ofNat zero)) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p
    let S₁ := Syn.shift S
    let m₁ := Syn.shift m
    let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk
    have hSi : Δ ⊢[PRAAx] integralRect p₁ S₁ m₁ m₁ := by
      simpa only [Δ, p₁, S₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hS_int.shift.wk
    have hnzm₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
        nonzero (cell (Syn.shift S₁) (var 0) (var 0))) := by
      simpa only [Δ, S₁, m₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero,
        subst_cell, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
        subst_succ_eq_shift] using hS_nz.shift.wk
    have hnzi : Δ ⊢[PRAAx] nonzero (cell S₁ (var 0) (var 0)) := by
      have hallE : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶ nonzero (cell S₁ (var 0) (var 0)) := by
        simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift] using hnzm₁.allE (var 0)
      exact Prf.impE hallE Prf.hyp0
    have hpos0₁ : Δ ⊢[PRAAx] (diagValSum p₁ S₁ m₁).pos ≐ zero := by
      have hsub : Syn.subst (fun i : Fin n => (var i.succ : PTm (n + 1))) (diagValSum p S m).pos =
          (diagValSum (Syn.subst (fun i : Fin n => (var i.succ : PTm (n + 1))) p)
            (Syn.subst (fun i : Fin n => (var i.succ : PTm (n + 1))) S)
            (Syn.subst (fun i : Fin n => (var i.succ : PTm (n + 1))) m)).pos :=
        congrArg ZT.pos (subst_diagValSum (fun i : Fin n => (var i.succ : PTm (n + 1))) p S m)
      simpa only [Δ, p₁, S₁, m₁, Fm.shift, Fm.subst_eq, hsub, ConciseIPRA.PTm.subst_zero,
        Syn.shift] using Prf.wk (ψ := lt (var 0) m₁) hpos0.shift
    have helim := sum_zero_elim diagValBody.pos hpos0₁ (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have hcongrPos : Δ ⊢[PRAAx] inst2 diagValBody.pos (var 0) (pairT p₁ S₁) ≐
        (value p₁ (cell S₁ (var 0) (var 0))).pos := by
      simp only [diagValBody, inst2, subst_numeratorOf, Foundations.GapDecision.subst_zabs,
        AnalyticNumberTheory.FactorVector.subst_val, subst_cell, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      ipra_congr ((value (var 0) (cell (var 1) (var 2) (var 2))).pos : PTm 3)
        with [(fst_pair p₁ S₁ : Δ ⊢[PRAAx] _), (snd_pair p₁ S₁ : Δ ⊢[PRAAx] _),
          (.eqRefl (var 0) : Δ ⊢[PRAAx] _)]
        using [subst_numeratorOf, Foundations.GapDecision.subst_zabs,
          AnalyticNumberTheory.FactorVector.subst_val, subst_cell]
    have hvpos0 : Δ ⊢[PRAAx] (value p₁ (cell S₁ (var 0) (var 0))).pos ≐ zero :=
      hcongrPos.eqSymm.eqTrans helim
    have hvneg0 : Δ ⊢[PRAAx] (value p₁ (cell S₁ (var 0) (var 0))).neg ≐ zero :=
      denominator_valuation_zero p₁ (cell S₁ (var 0) (var 0)) hp₁
        (integralRect_at hSi Prf.hyp0 Prf.hyp0)
    have hle : Δ ⊢[PRAAx] zle (value p₁ (cell S₁ (var 0) (var 0))) (ZT.ofNat zero) :=
      le_congr ((add_zero _).eqTrans hvpos0).eqSymm ((zero_add _).eqTrans hvneg0).eqSymm (le_refl zero)
    exact .andI hnzi hle
  have hSinvInt := integralRect_diagInvMat p S m hp hunit
  have hLInt := (local_smith_unimodular_left p A m m hp hA).andE₁
  have hRInt := (local_smith_unimodular_right p A m m hp hA).andE₁
  have hInvInt : Γ ⊢[PRAAx] integralRect p (localSmithInv p A m) m m :=
    integralRect_matMul p (matMul R (diagInvMat S m) m m m) L m m m hp
      (integralRect_matMul p R (diagInvMat S m) m m m hp hRInt hSinvInt) hLInt
  exact .andI hA (.andI hInvInt (.andI (localSmithInv_mul_right p A m hp hA hdet)
    (localSmithInv_mul_left p A m hp hA hdet)))

/-- The last invariant factor `cell (smithS p A m m) (pred m) (pred m)` multiplies `localSmithInv p A m`
into a `p`-integral matrix. -/
theorem local_smith_inv_annihilator (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m)
    (hm : Γ ⊢[PRAAx] lt zero m) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    let dLast := cell (smithS p A m m) (PTm.pred m) (PTm.pred m)
    Γ ⊢[PRAAx] integralRect p (scaleMat dLast (localSmithInv p A m) m m) m m := by
  intro dLast
  let S := smithS p A m m
  let L := smithL p A m m
  let R := smithR p A m m
  have hfac : Γ ⊢[PRAAx] matEq (scaleMat dLast (localSmithInv p A m) m m)
      (matMul (matMul R (scaleMat dLast (diagInvMat S m) m m) m m m) L m m m) m m := by
    have h1 : Γ ⊢[PRAAx] _ :=
      matEq_symm (scaleMat_mul_right dLast (matMul R (diagInvMat S m) m m m) L m m m)
    have h2 : Γ ⊢[PRAAx] _ :=
      matMul_congr_left L m m m (matEq_symm (scaleMat_mul_left dLast R (diagInvMat S m) m m m))
    exact matEq_trans h1 h2
  have hS_nz := (local_smith_square_nonzero_iff p A m hp hA).iffMp hdet
  have hCoreInt : Γ ⊢[PRAAx] integralRect p (scaleMat dLast (diagInvMat S m) m m) m m := by
    refine integralRect_intro p (scaleMat dLast (diagInvMat S m) m m) m m ?_
    let p₂ := Syn.shift (Syn.shift p)
    let A₂ := Syn.shift (Syn.shift A)
    let m₂ := Syn.shift (Syn.shift m)
    let S₂ := smithS p₂ A₂ m₂ m₂
    let dLast₂ := cell S₂ (PTm.pred m₂) (PTm.pred m₂)
    let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
        AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
    have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ m₂ m₂ := by
      simpa only [Δ, p₂, A₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
    have hm₂ : Δ ⊢[PRAAx] lt zero m₂ := by
      simpa only [Δ, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt,
        ConciseIPRA.PTm.subst_zero, Syn.shift] using hm.shift.shift.wk.wk
    have hSnz₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶
        nonzero (cell (Syn.shift S₂) (var 0) (var 0))) := by
      simpa only [Δ, p₂, A₂, m₂, S₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_all,
        Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, subst_smithS, Syn.subst_var,
        Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
        hS_nz.shift.shift.wk.wk
    have hcell : Δ ⊢[PRAAx] _ :=
      scaleMat_at dLast₂ (diagInvMat S₂ m₂) m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · let Δe := (var 1 ≐ var 0) :: Δ
      have hm_eq : Δe ⊢[PRAAx] m₂ ≐ succ (PTm.pred m₂) := by
        refine .orE (zero_or_succ m₂) ?_ Prf.hyp0
        exact lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 hm₂.wk.wk)
      have hpm : Δe ⊢[PRAAx] lt (PTm.pred m₂) m₂ :=
        lt_congr (.eqRefl _) hm_eq.eqSymm (Order.lt_succ_of_le (le_refl (PTm.pred m₂)))
      have hle_ipm : Δe ⊢[PRAAx] le (var 1) (PTm.pred m₂) :=
        Order.le_of_lt_succ (lt_congr (.eqRefl _) hm_eq Prf.hyp1.wk)
      have hdiv := local_smith_diag_div p₂ A₂ m₂ m₂ (var 1) (PTm.pred m₂) hp₂.wk hA₂.wk
        (lt_congr (.eqRefl _) (minNat_self m₂).eqSymm Prf.hyp1.wk)
        (lt_congr (.eqRefl _) (minNat_self m₂).eqSymm hpm) hle_ipm
      have hnzi : Δe ⊢[PRAAx] nonzero (cell S₂ (var 1) (var 1)) := by
        have hallE : Δe ⊢[PRAAx] lt (var 1) m₂ ⟶ nonzero (cell S₂ (var 1) (var 1)) := by
          simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
            Syn.inst_zero, Syn.subst_inst_shift] using (hSnz₂.wk : Δe ⊢[PRAAx] _).allE (var 1)
        exact Prf.impE hallE Prf.hyp1.wk
      have hintdiv := integral_divide_of_le hp₂.wk hnzi hdiv.andE₁
      have hdv : Δe ⊢[PRAAx] _ := diagInvVec_at S₂ m₂ (var 1) Prf.hyp1.wk
      have hdiag : Δe ⊢[PRAAx] _ :=
        diagMat_diag m₂ (diagInvVec S₂ m₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      have hmul : Δe ⊢[PRAAx] multiply dLast₂ (cell (diagInvMat S₂ m₂) (var 1) (var 0)) ≐
          divide dLast₂ (cell S₂ (var 1) (var 1)) :=
        multiply_congr (.eqRefl dLast₂) (hdiag.eqTrans hdv)
      have hint := integral_congr (.eqRefl p₂) (hcell.wk.eqTrans hmul).eqSymm hintdiv
      simpa only [Δe, Δ, p₂, A₂, m₂, S₂, dLast₂, S, dLast, Syn.shift, subst_scaleMat,
        subst_cell, subst_smithS, PTm.subst_pred, subst_diagInvMat] using hint
    · let Δn := neg (var 1 ≐ var 0) :: Δ
      have hdiag0 : Δn ⊢[PRAAx] cell (diagInvMat S₂ m₂) (var 1) (var 0) ≐ scalarZero :=
        diagMat_off m₂ (diagInvVec S₂ m₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      have hmul0 := (multiply_congr (.eqRefl dLast₂) hdiag0).eqTrans (multiply_zero_right dLast₂)
      have hint := integral_congr (.eqRefl p₂) (hcell.wk.eqTrans hmul0).eqSymm (integral_zero p₂ hp₂.wk)
      simpa only [Δn, Δ, p₂, A₂, m₂, S₂, dLast₂, S, dLast, Syn.shift, subst_scaleMat,
        subst_cell, subst_smithS, PTm.subst_pred, subst_diagInvMat] using hint
  have hLInt := (local_smith_unimodular_left p A m m hp hA).andE₁
  have hRInt := (local_smith_unimodular_right p A m m hp hA).andE₁
  have hFullInt := integralRect_matMul p (matMul R (scaleMat dLast (diagInvMat S m) m m) m m m)
    L m m m hp (integralRect_matMul p R (scaleMat dLast (diagInvMat S m) m m) m m m hp hRInt hCoreInt) hLInt
  exact integralRect_congr_matEq p (scaleMat dLast (localSmithInv p A m) m m)
    (matMul (matMul R (scaleMat dLast (diagInvMat S m) m m) m m m) L m m m) m m
    hp (wellFormedRect_scaleMat dLast (localSmithInv p A m) m m) hfac hFullInt

#print axioms matMul_diag_diagInv_right
#print axioms integralRect_diagInvMat
#print axioms integralRect_clearMat
#print axioms rat_local_smith_factorization
#print axioms rat_local_smith_off_diag_zero
#print axioms rat_local_smith_diag_div
#print axioms rat_local_smith_square_nonzero_iff
#print axioms rat_local_smith_square_det_val
#print axioms localSmithInv_mul_right
#print axioms localSmithInv_mul_left
#print axioms ratSmithInv_mul_right
#print axioms ratSmithInv_mul_left
#print axioms unimodular_of_det_val_zero
#print axioms local_smith_inv_annihilator

end LeanProofs.IPRA.Analysis.RationalLocalInversion
