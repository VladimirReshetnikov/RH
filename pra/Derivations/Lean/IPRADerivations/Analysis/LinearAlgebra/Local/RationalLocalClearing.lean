import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeFloor
import IPRADerivations.Core.SumSplit

/-!
# `p`-Local Smith Denominator Clearing and Universal Optimal Clearing Matrices

General `p`-local clearing cost and optimal left/right clearing factorizations outside `GRH/`:

- Section 1: Scalar `clearExp` reciprocal clearing (`integral_recip_clearExp_mul`,
  `integral_mul_recip_clearExp`) and rectangular-diagonal matrix multiplication laws
  (`isRectDiagMat`, `matMul_rectDiag_left_lt/ge`, `matMul_rectDiag_right_lt/ge`).
- Section 2: Smith diagonal clearing exponents `smithClearExpAt`, optimal valuation clearing cost
  `clearCost`, diagonal clearing matrices `clearDiagMat` and `clearDiagInvMat`, and their
  exact determinant valuations (`clearDiagMat_det_val`, `clearDiagInvMat_det_val`).
- Section 3: Explicit optimal right (`colClearMat`) and left (`rowClearMat`) clearing matrices,
  integrality and determinant valuation theorems, universal integral factorization theorems
  (`colClearMat_universal_factor`, `rowClearMat_universal_factor`), and determinant valuation
  optimality (`colClearMat_optimal`, `clearCost_le_det_val_of_left_integral`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply denominator_valuation_zero)
open RationalDivision (reciprocal reciprocal_guard reciprocal_congr rationalEq_of_eq
  rationalEq_refl rationalEq_symm rationalEq_trans multiply_rationalEq_congr multiply_zero_left
  multiply_zero_right)
open RationalMatrixAlgebra (isLt condVal condVal_one condVal_zero subst_isLt subst_condVal
  cell_congr matEq matEq_symm matEq_trans matMul matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right matMul_cell_single matMul_cell_zero matMul_diag_left
  matMul_diag_right subst_matMul wellFormedRect_at wellFormedRect_matMul integralRect
  integralRectRow integralRect_intro integralRect_at integralRect_congr_matEq integralRect_matMul
  integralRect_diagMat integralMatrix_of_integralRect integral_congr integral_zero
  integral_of_rationalEq subst_integralRect diagMat subst_diagMat diagMat_diag diagMat_off
  identityMat unimodular_det_unit determinant_congr_matEq determinant_matMul
  determinant_identityMat)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeValuation (nonzero value ratio subst_ratio value_ratio congr_value value_multiply)
open RationalPrimeValuationOrder (clearExp subst_clearExp clearExp_integral
  clearExp_zero_of_eq_zero clearExp_eq_monus_of_nonzero value_one value_reciprocal zle_refl
  zle_congr zle_add nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLocalSmith (minNat subst_minNat minNat_le_left minNat_le_right minNat_eq_or isDiagMat
  isDiagMat_intro diagValSum subst_diagValSum toZ_diagValSum_zero toZ_diagValSum_succ
  nonzero_or_rationalEq_zero nonzero_multiply_iff determinant_diag_val)
open RationalLocalInversion (diagInvVec diagInvVec_at diagInvMat subst_diagInvMat
  ratSmithL ratSmithLinv ratSmithR ratSmithRinv ratSmithS
  subst_ratSmithL subst_ratSmithLinv subst_ratSmithR subst_ratSmithRinv subst_ratSmithS
  rat_local_smith_unimodular_left rat_local_smith_unimodular_right
  rat_local_smith_factorization rat_local_smith_off_diag_zero
  matMul_diag_diagInv_right matMul_diag_diagInv_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Scalar `clearExp` division and rectangular-diagonal multiplication -/

private theorem lt_minNat_of_lt_both {j M N : PTm n}
    (hM : Γ ⊢[PRAAx] lt j M) (hN : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt j (minNat M N) :=
  .orE (minNat_eq_or M N)
    (lt_congr (.eqRefl j) Prf.hyp0.eqSymm hM.wk)
    (lt_congr (.eqRefl j) Prf.hyp0.eqSymm hN.wk)

theorem ratio_congr {p p' a a' b b' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] ratio p a b ≐ ratio p' a' b' := by
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3) with [hp, ha, hb]

theorem clearExp_congr {p p' x x' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] clearExp p x ≐ clearExp p' x' := by
  ipra_congr (clearExp (var 0) (var 1) : PTm 2) with [hp, hx]

theorem clearExp_integral_right (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (multiply x (ratio p (clearExp p x) zero)) :=
  integral_congr (.eqRefl p) (multiply_commutative _ _) (clearExp_integral p x hp)

theorem integral_recip_ratio_zero_zero (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (reciprocal (ratio p zero zero)) := by
  refine integral_of_nonnegative p _ hp (reciprocal_guard (ratio p zero zero)) (.impI ?_)
  let Δ := nonzero (reciprocal (ratio p zero zero)) :: Γ
  have hp' : Δ ⊢[PRAAx] prime p := hp.wk
  have vr := value_ratio p (zero : PTm n) (zero : PTm n) hp'
  have vrec := value_reciprocal p (ratio p zero zero) hp' vr.andE₁
  have h0 : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat zero) (value p (reciprocal (ratio p zero zero))) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq vrec.andE₂
    have e2 := ZT.toZ_eq vr.andE₂
    rw [ZT.toZ_neg, e2] at e1
    rw [ZT.toZ_ofNat]
    simp only [ZT.toZ, Q.mk_zero, map_zero, sub_self, neg_zero] at e1 ⊢
    exact e1.symm
  exact zle_congr (.eqRefl _) h0 (zle_refl (ZT.ofNat zero))

theorem integral_recip_clearExp_mul (p r x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hrx : Γ ⊢[PRAAx] integral p (multiply r x)) :
    Γ ⊢[PRAAx] integral p (multiply (reciprocal (ratio p (clearExp p r) zero)) x) := by
  refine integral_of_nonnegative p _ hp (multiply_guard _ _) (.impI ?_)
  let Δ := nonzero (multiply (reciprocal (ratio p (clearExp p r) zero)) x) :: Γ
  have hp' : Δ ⊢[PRAAx] prime p := hp.wk
  have hx' : Δ ⊢[PRAAx] integral p x := hx.wk
  have hrx' : Δ ⊢[PRAAx] integral p (multiply r x) := hrx.wk
  have hxNz : Δ ⊢[PRAAx] nonzero x :=
    ((nonzero_multiply_iff (reciprocal (ratio p (clearExp p r) zero)) x).iffMp Prf.hyp0).andE₂
  have vr := value_ratio p (clearExp p r) zero hp'
  have vrec := value_reciprocal p (ratio p (clearExp p r) zero) hp' vr.andE₁
  have vm := value_multiply p (reciprocal (ratio p (clearExp p r) zero)) x hp' vrec.andE₁ hxNz
  have hzOrNeg : Δ ⊢[PRAAx] rationalEq r scalarZero ⋎ nonzero r :=
    .orE (nonzero_or_rationalEq_zero r) (.orI₂ Prf.hyp0) (.orI₁ Prf.hyp0)
  refine .orE hzOrNeg ?_ ?_
  · let Δ0 := rationalEq r scalarZero :: Δ
    have hce := clearExp_zero_of_eq_zero (p := p) (Prf.hyp0 : Δ0 ⊢[PRAAx] _)
    have hdx : Δ0 ⊢[PRAAx] _ := denominator_valuation_zero p x (hp'.wk : Δ0 ⊢[PRAAx] _) hx'.wk
    have hv : Δ0 ⊢[PRAAx] ZT.eq (value p (multiply (reciprocal (ratio p (clearExp p r) zero)) x))
        ⟨(value p x).pos, zero⟩ := by
      refine ZT.derive ?_
      have eM := ZT.toZ_eq (vm.wk.andE₂ : Δ0 ⊢[PRAAx] _)
      have eRec := ZT.toZ_eq (vrec.wk.andE₂ : Δ0 ⊢[PRAAx] _)
      have eR := ZT.toZ_eq (vr.wk.andE₂ : Δ0 ⊢[PRAAx] _)
      have eC := natEq hce
      have eDx : Groth.ι (Q.mk Δ0 (value p x).neg) = Groth.ι (Q.mk Δ0 zero) := natEq hdx
      rw [ZT.toZ_add] at eM
      rw [ZT.toZ_neg] at eRec
      simp only [ZT.toZ, Q.mk_zero, map_zero] at eM eRec eR eC eDx ⊢
      linear_combination eM + eRec - eR - eC - eDx
    have hzle : Δ0 ⊢[PRAAx] zle (ZT.ofNat zero) ⟨(value p x).pos, zero⟩ :=
      le_congr (zero_add zero).eqSymm (add_zero _).eqSymm (zero_le (value p x).pos)
    exact zle_congr (.eqRefl _) hv.eqSymm hzle
  · let Δn := nonzero r :: Δ
    have hrNz : Δn ⊢[PRAAx] nonzero r := Prf.hyp0
    refine .orE (le_total (value p r).neg (value p r).pos) ?_ ?_
    · let Δle := le (value p r).neg (value p r).pos :: Δn
      have hmon : Δle ⊢[PRAAx] PTm.monus (value p r).neg (value p r).pos ≐ zero := Prf.hyp0
      have hce : Δle ⊢[PRAAx] clearExp p r ≐ zero :=
        (clearExp_eq_monus_of_nonzero hrNz.wk).eqTrans hmon
      have hdx : Δle ⊢[PRAAx] _ := denominator_valuation_zero p x (hp'.wk.wk : Δle ⊢[PRAAx] _) hx'.wk.wk
      have hv : Δle ⊢[PRAAx] ZT.eq (value p (multiply (reciprocal (ratio p (clearExp p r) zero)) x))
          ⟨(value p x).pos, zero⟩ := by
        refine ZT.derive ?_
        have eM := ZT.toZ_eq (vm.wk.wk.andE₂ : Δle ⊢[PRAAx] _)
        have eRec := ZT.toZ_eq (vrec.wk.wk.andE₂ : Δle ⊢[PRAAx] _)
        have eR := ZT.toZ_eq (vr.wk.wk.andE₂ : Δle ⊢[PRAAx] _)
        have eC := natEq hce
        have eDx : Groth.ι (Q.mk Δle (value p x).neg) = Groth.ι (Q.mk Δle zero) := natEq hdx
        rw [ZT.toZ_add] at eM
        rw [ZT.toZ_neg] at eRec
        simp only [ZT.toZ, Q.mk_zero, map_zero] at eM eRec eR eC eDx ⊢
        linear_combination eM + eRec - eR - eC - eDx
      have hzle : Δle ⊢[PRAAx] zle (ZT.ofNat zero) ⟨(value p x).pos, zero⟩ :=
        le_congr (zero_add zero).eqSymm (add_zero _).eqSymm (zero_le (value p x).pos)
      exact zle_congr (.eqRefl _) hv.eqSymm hzle
    · let Δge := le (value p r).pos (value p r).neg :: Δn
      have hsplit : Δge ⊢[PRAAx] (value p r).neg ≐
          (value p r).pos + PTm.monus (value p r).neg (value p r).pos :=
        eq_add_of_le Prf.hyp0
      have hce : Δge ⊢[PRAAx] clearExp p r ≐ PTm.monus (value p r).neg (value p r).pos :=
        clearExp_eq_monus_of_nonzero hrNz.wk
      have vrx : Δge ⊢[PRAAx] _ := value_multiply p r x (hp'.wk.wk : Δge ⊢[PRAAx] _) hrNz.wk hxNz.wk.wk
      have hdrx : Δge ⊢[PRAAx] _ := denominator_valuation_zero p (multiply r x) (hp'.wk.wk : Δge ⊢[PRAAx] _) hrx'.wk.wk
      have hv : Δge ⊢[PRAAx] ZT.eq (value p (multiply (reciprocal (ratio p (clearExp p r) zero)) x))
          ⟨(value p (multiply r x)).pos, zero⟩ := by
        refine ZT.derive ?_
        have eM := ZT.toZ_eq (vm.wk.wk.andE₂ : Δge ⊢[PRAAx] _)
        have eRec := ZT.toZ_eq (vrec.wk.wk.andE₂ : Δge ⊢[PRAAx] _)
        have eR := ZT.toZ_eq (vr.wk.wk.andE₂ : Δge ⊢[PRAAx] _)
        have eC := natEq hce
        have eSplit := natEq hsplit
        have eVRX := ZT.toZ_eq vrx.andE₂
        have eDRX : Groth.ι (Q.mk Δge (value p (multiply r x)).neg) = Groth.ι (Q.mk Δge zero) := natEq hdrx
        rw [ZT.toZ_add] at eM
        rw [ZT.toZ_neg] at eRec
        rw [ZT.toZ_add] at eVRX
        simp only [ZT.toZ, Q.mk_zero, Q.mk_add, map_zero, map_add] at eM eRec eR eC eSplit eVRX eDRX ⊢
        linear_combination eM + eRec - eR - eC + eSplit - eVRX - eDRX
      have hzle : Δge ⊢[PRAAx] zle (ZT.ofNat zero) ⟨(value p (multiply r x)).pos, zero⟩ :=
        le_congr (zero_add zero).eqSymm (add_zero _).eqSymm
          (zero_le (value p (multiply r x)).pos)
      exact zle_congr (.eqRefl _) hv.eqSymm hzle

theorem integral_mul_recip_clearExp (p x r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hxr : Γ ⊢[PRAAx] integral p (multiply x r)) :
    Γ ⊢[PRAAx] integral p (multiply x (reciprocal (ratio p (clearExp p r) zero))) :=
  integral_congr (.eqRefl p) (multiply_commutative _ _)
    (integral_recip_clearExp_mul p r x hp hx (integral_congr (.eqRefl p) (multiply_commutative _ _) hxr))

/-- `S` (`M × N`) is rectangular-diagonal: every off-diagonal cell `(i, j)` (`i < M`, `j < N`,
`i ≠ j`) equals zero rationally. -/
def isRectDiagMat (S M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      neg (var 1 ≐ var 0) ⟶
        rationalEq (cell (Syn.shift (Syn.shift S)) (var 1) (var 0)) scalarZero))

ipra_subst isRectDiagMat [subst_lt, RationalArgmin.subst_rationalEq, subst_cell,
  RationalGaussianEmbedding.subst_scalarZero, Syn.subst_shift, Syn.shift_subst]

theorem isRectDiagMat_intro (S M N : PTm n)
    (h : (neg (var 1 ≐ var 0) :: lt (var 0) (Syn.shift (Syn.shift N)) ::
      lt (var 1) (Syn.shift (Syn.shift M)) :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      rationalEq (cell (Syn.shift (Syn.shift S)) (var 1) (var 0)) scalarZero) :
    Γ ⊢[PRAAx] isRectDiagMat S M N := by
  unfold isRectDiagMat
  ipra_enter [hi, hj, hne] using [subst_neg, subst_rationalEq, subst_cell,
    RationalGaussianEmbedding.subst_scalarZero]
  exact h

theorem isRectDiagMat_at {S M N i j : PTm n} (h : Γ ⊢[PRAAx] isRectDiagMat S M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell S i j) scalarZero := by
  have row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (Syn.shift i ≐ var 0) ⟶
      rationalEq (cell (Syn.shift S) (Syn.shift i) (var 0)) scalarZero) := by
    ipra_elim h at i with [hi] using [isRectDiagMat, subst_neg, subst_rationalEq, subst_cell,
      RationalGaussianEmbedding.subst_scalarZero, RationalMatrixAlgebra.subst_up_shift]
  ipra_elim row at j with [hj, hne] using [subst_neg, subst_rationalEq, subst_cell,
    RationalGaussianEmbedding.subst_scalarZero]

theorem isRectDiagMat_ratSmithS (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] isRectDiagMat (ratSmithS p A M N) M N := by
  unfold isRectDiagMat
  ipra_enter [hi, hj, hne] with [hp] using [AnalyticNumberTheory.Fermat.subst_prime,
    subst_neg, subst_rationalEq, subst_cell, subst_ratSmithS, RationalGaussianEmbedding.subst_scalarZero]
  exact rat_local_smith_off_diag_zero _ _ _ _ _ _ hp hi hj hne

theorem matMul_rectDiag_left_lt (S B M N K i j : PTm n)
    (hS : Γ ⊢[PRAAx] isRectDiagMat S M N) (hiM : Γ ⊢[PRAAx] lt i M)
    (hiN : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul S B M N K) i j) (multiply (cell S i i) (cell B i j)) := by
  refine rationalEq_of_eq (matMul_cell_single hiM hj hiN ?_)
  ipra_enter [hk, hne] with [hS, hiM] using [subst_isRectDiagMat]
  have hz := isRectDiagMat_at hS hiM hk (Order.ne_symm hne)
  exact (multiply_rationalEq_congr hz (rationalEq_refl _)).eqTrans (multiply_zero_left _)

theorem matMul_rectDiag_left_ge (S B M N K i j : PTm n)
    (hS : Γ ⊢[PRAAx] isRectDiagMat S M N) (hiM : Γ ⊢[PRAAx] lt i M)
    (hiN : Γ ⊢[PRAAx] le N i) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul S B M N K) i j) scalarZero := by
  refine rationalEq_of_eq (matMul_cell_zero hiM hj ?_)
  ipra_enter [hk] with [hS, hiM, hiN] using [subst_isRectDiagMat]
  have hne := Common.ne_of_lt (lt_of_lt_of_le hk hiN)
  have hz := isRectDiagMat_at hS hiM hk (Order.ne_symm hne)
  exact (multiply_rationalEq_congr hz (rationalEq_refl _)).eqTrans (multiply_zero_left _)

theorem matMul_rectDiag_right_lt (C S P M N i j : PTm n)
    (hS : Γ ⊢[PRAAx] isRectDiagMat S M N) (hi : Γ ⊢[PRAAx] lt i P)
    (hjN : Γ ⊢[PRAAx] lt j N) (hjM : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul C S P M N) i j) (multiply (cell C i j) (cell S j j)) := by
  refine rationalEq_of_eq (matMul_cell_single hi hjN hjM ?_)
  ipra_enter [hk, hne] with [hS, hjN] using [subst_isRectDiagMat]
  have hz := isRectDiagMat_at hS hk hjN hne
  exact (multiply_rationalEq_congr (rationalEq_refl _) hz).eqTrans (multiply_zero_right _)

theorem matMul_rectDiag_right_ge (C S P M N i j : PTm n)
    (hS : Γ ⊢[PRAAx] isRectDiagMat S M N) (hi : Γ ⊢[PRAAx] lt i P)
    (hjN : Γ ⊢[PRAAx] lt j N) (hjM : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul C S P M N) i j) scalarZero := by
  refine rationalEq_of_eq (matMul_cell_zero hi hjN ?_)
  ipra_enter [hk] with [hS, hjN, hjM] using [subst_isRectDiagMat]
  have hne := Common.ne_of_lt (lt_of_lt_of_le hk hjM)
  have hz := isRectDiagMat_at hS hk hjN hne
  exact (multiply_rationalEq_congr (rationalEq_refl _) hz).eqTrans (multiply_zero_right _)

/-! ## Section 2: Smith clearing cost `clearCost` and diagonal clearing matrices -/

/-- Minimal `p`-clearing exponent at diagonal position `j`: `clearExp p (cell (ratSmithS p A M N) j j)`
for `j < min M N`, and `0` beyond. -/
def smithClearExpAt (p A M N j : PTm n) : PTm n :=
  condVal (isLt j (minNat M N)) (clearExp p (cell (ratSmithS p A M N) j j)) zero

ipra_subst smithClearExpAt [subst_condVal, subst_isLt, subst_minNat, subst_clearExp,
  subst_cell, subst_ratSmithS, ConciseIPRA.PTm.subst_zero]

theorem smithClearExpAt_lt {p A M N j : PTm n} (hj : Γ ⊢[PRAAx] lt j (minNat M N)) :
    Γ ⊢[PRAAx] smithClearExpAt p A M N j ≐ clearExp p (cell (ratSmithS p A M N) j j) :=
  condVal_one (RationalMatrixAlgebra.isLt_of_lt hj)

theorem smithClearExpAt_ge {p A M N j : PTm n} (hj : Γ ⊢[PRAAx] le (minNat M N) j) :
    Γ ⊢[PRAAx] smithClearExpAt p A M N j ≐ zero :=
  condVal_zero (RationalMatrixAlgebra.isLt_of_le hj)

private def clearCostBody : PTm 2 :=
  let p : PTm 2 := fstT (var 1)
  let A : PTm 2 := fstT (sndT (var 1))
  let M : PTm 2 := fstT (sndT (sndT (var 1)))
  let N : PTm 2 := sndT (sndT (sndT (var 1)))
  clearExp p (cell (ratSmithS p A M N) (var 0) (var 0))

private def clearCostDiagBody : PTm 2 :=
  let p : PTm 2 := fstT (var 1)
  let A : PTm 2 := fstT (sndT (var 1))
  let M : PTm 2 := fstT (sndT (sndT (var 1)))
  let N : PTm 2 := sndT (sndT (sndT (var 1)))
  smithClearExpAt p A M N (var 0)

/-- Optimal total `p`-clearing exponent `∑_{j < min M N} clearExp p (cell (ratSmithS p A M N) j j)`. -/
def clearCost (p A M N : PTm n) : PTm n :=
  ap2 (sumF clearCostBody) (minNat M N) (pairT p (pairT A (pairT M N)))

ipra_subst clearCost [subst_ap2, subst_minNat, subst_pairT]

private theorem clearCostBody_at (p A M N j : PTm n) :
    Γ ⊢[PRAAx] inst2 clearCostBody j (pairT p (pairT A (pairT M N))) ≐
      clearExp p (cell (ratSmithS p A M N) j j) := by
  simp only [clearCostBody, inst2, subst_clearExp, subst_cell, subst_ratSmithS, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp' : Γ ⊢[PRAAx] fstT (pairT p (pairT A (pairT M N))) ≐ p := fst_pair _ _
  have hA' : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT A (pairT M N)))) ≐ A :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hM' : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT p (pairT A (pairT M N))))) ≐ M :=
    (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hN' : Γ ⊢[PRAAx] sndT (sndT (sndT (pairT p (pairT A (pairT M N))))) ≐ N :=
    (congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  ipra_congr (clearExp (var 0) (cell (ratSmithS (var 0) (var 1) (var 2) (var 3)) (var 4) (var 4)) : PTm 5)
    with [hp', hA', hM', hN', (.eqRefl j : Γ ⊢[PRAAx] _)]
    using [subst_clearExp, subst_cell, subst_ratSmithS]

private theorem clearCostDiagBody_at (p A M N j : PTm n) :
    Γ ⊢[PRAAx] inst2 clearCostDiagBody j (pairT p (pairT A (pairT M N))) ≐
      smithClearExpAt p A M N j := by
  simp only [clearCostDiagBody, inst2, subst_smithClearExpAt, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp' : Γ ⊢[PRAAx] fstT (pairT p (pairT A (pairT M N))) ≐ p := fst_pair _ _
  have hA' : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT A (pairT M N)))) ≐ A :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hM' : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT p (pairT A (pairT M N))))) ≐ M :=
    (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hN' : Γ ⊢[PRAAx] sndT (sndT (sndT (pairT p (pairT A (pairT M N))))) ≐ N :=
    (congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  ipra_congr (smithClearExpAt (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hp', hA', hM', hN', (.eqRefl j : Γ ⊢[PRAAx] _)]
    using [subst_smithClearExpAt]

private theorem clearCostDiagSum_eq {p A M N K : PTm n} (hK : Γ ⊢[PRAAx] le (minNat M N) K) :
    Γ ⊢[PRAAx] ap2 (sumF clearCostDiagBody) K (pairT p (pairT A (pairT M N))) ≐
      clearCost p A M N := by
  have hcut := sum_cut_at clearCostDiagBody (x := pairT p (pairT A (pairT M N))) hK ?_
  · refine hcut.eqTrans (sum_congr_bounded clearCostDiagBody clearCostBody
      (pairT p (pairT A (pairT M N))) (pairT p (pairT A (pairT M N))) (minNat M N) ?_)
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let Δ := lt (var 0) (minNat M₁ N₁) :: Γ.map Fm.shift
    have hL : Δ ⊢[PRAAx] inst2 clearCostDiagBody (var 0) (pairT p₁ (pairT A₁ (pairT M₁ N₁))) ≐
        clearExp p₁ (cell (ratSmithS p₁ A₁ M₁ N₁) (var 0) (var 0)) :=
      (clearCostDiagBody_at p₁ A₁ M₁ N₁ (var 0)).eqTrans
        (smithClearExpAt_lt (Prf.hyp0 : Δ ⊢[PRAAx] _))
    have hR := clearCostBody_at (Γ := Δ) p₁ A₁ M₁ N₁ (var 0)
    simpa only [Δ, p₁, A₁, M₁, N₁, Syn.shift, subst_pairT, subst_minNat] using hL.eqTrans hR.eqSymm
  · refine .allI ?_
    let p₁ := Syn.shift p
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let j : PTm (n + 1) := minNat M₁ N₁ + var 0
    have hj : Γ.map Fm.shift ⊢[PRAAx] le (minNat M₁ N₁) j := le_add_right _ _
    have hres := (clearCostDiagBody_at (Γ := Γ.map Fm.shift) p₁ A₁ M₁ N₁ j).eqTrans
      (smithClearExpAt_ge hj)
    simpa only [p₁, A₁, M₁, N₁, j, Syn.shift, subst_pairT, subst_minNat] using hres

private def clearDiagBody : PTm 2 :=
  let p : PTm 2 := fstT (var 1)
  let A : PTm 2 := fstT (sndT (var 1))
  let M : PTm 2 := fstT (sndT (sndT (var 1)))
  let N : PTm 2 := sndT (sndT (sndT (var 1)))
  ratio p (smithClearExpAt p A M N (var 0)) zero

/-- Vector of diagonal `p`-clearing powers `p^(smithClearExpAt p A M N j)` for `j < K`. -/
def clearDiagVec (p A M N K : PTm n) : PTm n :=
  sequence clearDiagBody K (pairT p (pairT A (pairT M N)))

/-- Diagonal `K × K` clearing matrix whose `j`-th diagonal entry clears `ratSmithS p A M N`. -/
def clearDiagMat (p A M N K : PTm n) : PTm n := diagMat K (clearDiagVec p A M N K)

/-- Explicit inverse diagonal matrix `(clearDiagMat p A M N K)⁻¹`. -/
def clearDiagInvMat (p A M N K : PTm n) : PTm n := diagInvMat (clearDiagMat p A M N K) K

ipra_subst clearDiagVec [subst_sequence, subst_pairT]
ipra_subst clearDiagMat [subst_diagMat, subst_clearDiagVec]
ipra_subst clearDiagInvMat [subst_diagInvMat, subst_clearDiagMat]

theorem clearDiagVec_at (p A M N K j : PTm n) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] entry (clearDiagVec p A M N K) j ≐ ratio p (smithClearExpAt p A M N j) zero := by
  have hdec := sequence_decode (x := pairT p (pairT A (pairT M N))) clearDiagBody hj
  refine hdec.eqTrans ?_
  simp only [clearDiagBody, inst2, subst_ratio, subst_smithClearExpAt, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp' : Γ ⊢[PRAAx] fstT (pairT p (pairT A (pairT M N))) ≐ p := fst_pair _ _
  have hA' : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT A (pairT M N)))) ≐ A :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hM' : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT p (pairT A (pairT M N))))) ≐ M :=
    (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hN' : Γ ⊢[PRAAx] sndT (sndT (sndT (pairT p (pairT A (pairT M N))))) ≐ N :=
    (congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  ipra_congr (ratio (var 0) (smithClearExpAt (var 0) (var 1) (var 2) (var 3) (var 4)) zero : PTm 5)
    with [hp', hA', hM', hN', (.eqRefl j : Γ ⊢[PRAAx] _)]
    using [subst_ratio, subst_smithClearExpAt, ConciseIPRA.PTm.subst_zero]

theorem clearDiagMat_isDiag (p A M N K : PTm n) :
    Γ ⊢[PRAAx] isDiagMat (clearDiagMat p A M N K) K := by
  refine isDiagMat_intro (clearDiagMat p A M N K) K ?_
  let K₂ := Syn.shift (Syn.shift K)
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) K₂ :: lt (var 1) K₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h0 : Δ ⊢[PRAAx] _ := diagMat_off K₂ (clearDiagVec p₂ A₂ M₂ N₂ K₂) (var 1) (var 0)
    Prf.hyp1.wk Prf.hyp1 Prf.hyp0
  simpa only [Δ, p₂, A₂, M₂, N₂, K₂, Syn.shift, clearDiagMat, subst_diagMat, subst_clearDiagVec] using
    rationalEq_of_eq h0

theorem clearDiagMat_diag_nonzero (p A M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      nonzero (cell (Syn.shift (clearDiagMat p A M N K)) (var 0) (var 0))) := by
  refine .allI (.impI ?_)
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let M₁ := Syn.shift M
  let N₁ := Syn.shift N
  let K₁ := Syn.shift K
  let Δ := lt (var 0) K₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk
  have hdiag : Δ ⊢[PRAAx] _ := diagMat_diag K₁ (clearDiagVec p₁ A₁ M₁ N₁ K₁) (var 0) (var 0)
    Prf.hyp0 Prf.hyp0 (.eqRefl (var 0))
  have hvec : Δ ⊢[PRAAx] _ := clearDiagVec_at p₁ A₁ M₁ N₁ K₁ (var 0) Prf.hyp0
  have hnz := (value_ratio p₁ (smithClearExpAt p₁ A₁ M₁ N₁ (var 0)) zero hp₁).andE₁
  have hnzC := nonzero_of_rationalEq hnz (rationalEq_of_eq (hdiag.eqTrans hvec))
  simpa only [Δ, p₁, A₁, M₁, N₁, K₁, Syn.shift, clearDiagMat, subst_diagMat, subst_clearDiagVec] using
    hnzC

theorem clearDiagMat_integral (p A M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (clearDiagMat p A M N K) K K := by
  refine integralRect_diagMat p K (clearDiagVec p A M N K) hp (.allI (.impI ?_))
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let M₁ := Syn.shift M
  let N₁ := Syn.shift N
  let K₁ := Syn.shift K
  let Δ := lt (var 0) K₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk
  have hvec : Δ ⊢[PRAAx] _ := clearDiagVec_at p₁ A₁ M₁ N₁ K₁ (var 0) Prf.hyp0
  have hint := integral_congr (.eqRefl p₁) hvec.eqSymm
    (RationalPrimeValuationOrder.integral_ratio_zero p₁ (smithClearExpAt p₁ A₁ M₁ N₁ (var 0)) hp₁)
  simpa only [Δ, p₁, A₁, M₁, N₁, K₁, Syn.shift, subst_clearDiagVec] using hint

theorem clearDiagMat_mul_inv_right (p A M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (matMul (clearDiagMat p A M N K) (clearDiagInvMat p A M N K) K K K)
      (identityMat K) K K :=
  matMul_diag_diagInv_right (clearDiagMat p A M N K) K
    (clearDiagMat_isDiag p A M N K) (clearDiagMat_diag_nonzero p A M N K hp)

theorem clearDiagMat_mul_inv_left (p A M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (matMul (clearDiagInvMat p A M N K) (clearDiagMat p A M N K) K K K)
      (identityMat K) K K :=
  matMul_diag_diagInv_left (clearDiagMat p A M N K) K
    (clearDiagMat_isDiag p A M N K) (clearDiagMat_diag_nonzero p A M N K hp)

theorem clearDiagMat_det_val (p A M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] le (minNat M N) K) :
    Γ ⊢[PRAAx] nonzero (determinant (clearDiagMat p A M N K) K) ⋏
      ZT.eq (value p (determinant (clearDiagMat p A M N K) K)) (ZT.ofNat (clearCost p A M N)) := by
  let D := clearDiagMat p A M N K
  have hdv := determinant_diag_val p D K hp (clearDiagMat_isDiag p A M N K)
    (clearDiagMat_diag_nonzero p A M N K hp)
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let M₁ := Syn.shift M
  let N₁ := Syn.shift N
  let K₁ := Syn.shift K
  let D₁ := clearDiagMat p₁ A₁ M₁ N₁ K₁
  let params₁ := pairT p₁ (pairT A₁ (pairT M₁ N₁))
  let invFm : Fm PTm (n + 1) := le (var 0) K₁ ⟶
    ZT.eq (diagValSum p₁ D₁ (var 0)) (ZT.ofNat (ap2 (sumF clearCostDiagBody) (var 0) params₁))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_qfind (by trivial)
      [invFm, D₁, params₁, p₁, A₁, M₁, N₁, K₁, Fm.subst_imp, subst_le, ZT.subst_eq, subst_diagValSum,
       subst_clearDiagMat, ZT.subst_ofNat, subst_ap2, subst_pairT]
    · refine .impI ?_
      let Δ₀ := le zero K :: Γ
      change Δ₀ ⊢[PRAAx] ZT.eq (diagValSum p D zero)
        (ZT.ofNat (ap2 (sumF clearCostDiagBody) zero (pairT p (pairT A (pairT M N)))))
      refine ZT.derive ?_
      rw [toZ_diagValSum_zero, ZT.toZ_ofNat]
      have hz := natEq (sum_zero clearCostDiagBody (pairT p (pairT A (pairT M N))) (Γ := Δ₀))
      simp only [Q.mk_zero, map_zero] at hz ⊢
      exact hz.symm
    · refine .impI ?_
      let Δ := le (succ (var 0)) K₁ :: invFm :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ D₁ (succ (var 0)))
        (ZT.ofNat (ap2 (sumF clearCostDiagBody) (succ (var 0)) params₁))
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have hlt : Δ ⊢[PRAAx] lt (var 0) K₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ D₁ (var 0))
          (ZT.ofNat (ap2 (sumF clearCostDiagBody) (var 0) params₁)) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hcell : Δ ⊢[PRAAx] cell D₁ (var 0) (var 0) ≐
          ratio p₁ (smithClearExpAt p₁ A₁ M₁ N₁ (var 0)) zero :=
        (diagMat_diag K₁ (clearDiagVec p₁ A₁ M₁ N₁ K₁) (var 0) (var 0) hlt hlt (.eqRefl _)).eqTrans
          (clearDiagVec_at p₁ A₁ M₁ N₁ K₁ (var 0) hlt)
      have hvr := value_ratio p₁ (smithClearExpAt p₁ A₁ M₁ N₁ (var 0)) zero hp₁
      have hcv := congr_value p₁ (cell D₁ (var 0) (var 0))
        (ratio p₁ (smithClearExpAt p₁ A₁ M₁ N₁ (var 0)) zero) hp₁ hvr.andE₁
        (rationalEq_of_eq hcell)
      have hsumStep : Δ ⊢[PRAAx] ap2 (sumF clearCostDiagBody) (succ (var 0)) params₁ ≐
          ap2 (sumF clearCostDiagBody) (var 0) params₁ + smithClearExpAt p₁ A₁ M₁ N₁ (var 0) :=
        (sum_succ' clearCostDiagBody (var 0) params₁).eqTrans
          (congrAdd (.eqRefl _) (clearCostDiagBody_at p₁ A₁ M₁ N₁ (var 0)))
      refine ZT.derive ?_
      have eIH := ZT.toZ_eq hih
      have eCV := ZT.toZ_eq hcv.andE₂
      have eVR := ZT.toZ_eq hvr.andE₂
      have eSum := natEq hsumStep
      rw [toZ_diagValSum_succ, eIH, ZT.toZ_ofNat, ZT.toZ_ofNat]
      simp only [ZT.toZ, Q.mk_add, Q.mk_zero, map_add, map_zero] at eCV eVR eSum ⊢
      linear_combination eCV + eVR - eSum
  have hInst : Γ ⊢[PRAAx] le K K ⟶
      ZT.eq (diagValSum p D K) (ZT.ofNat (ap2 (sumF clearCostDiagBody) K (pairT p (pairT A (pairT M N))))) := by
    simpa only [invFm, D, D₁, params₁, p₁, A₁, M₁, N₁, K₁, Fm.subst_imp, subst_le, ZT.subst_eq,
      subst_diagValSum, subst_clearDiagMat, ZT.subst_ofNat, subst_ap2, subst_pairT, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using hall.allE K
  have hSumEq := Prf.impE hInst (le_refl K)
  have hCut := clearCostDiagSum_eq (p := p) (A := A) (M := M) (N := N) hK
  refine .andI hdv.andE₁ (ZT.derive ?_)
  have eDV := ZT.toZ_eq hdv.andE₂
  have eSE := ZT.toZ_eq hSumEq
  have eCut := natEq hCut
  rw [eDV, eSE, ZT.toZ_ofNat, ZT.toZ_ofNat, eCut]

theorem clearDiagInvMat_det_val (p A M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] le (minNat M N) K) :
    Γ ⊢[PRAAx] nonzero (determinant (clearDiagInvMat p A M N K) K) ⋏
      ZT.eq (value p (determinant (clearDiagInvMat p A M N K) K))
        (-(ZT.ofNat (clearCost p A M N))) := by
  let D := clearDiagMat p A M N K
  let Dinv := clearDiagInvMat p A M N K
  have hmul : Γ ⊢[PRAAx] rationalEq (multiply (determinant D K) (determinant Dinv K)) scalarOne :=
    rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) D Dinv K))
      (rationalEq_trans (determinant_congr_matEq _ (identityMat K) K (clearDiagMat_mul_inv_right p A M N K hp))
        (determinant_identityMat K))
  have hv1 := value_one p hp
  have hnzProd := nonzero_of_rationalEq hv1.andE₁ hmul
  have hnzInv : Γ ⊢[PRAAx] nonzero (determinant Dinv K) :=
    ((nonzero_multiply_iff (determinant D K) (determinant Dinv K)).iffMp hnzProd).andE₂
  have hdv := clearDiagMat_det_val p A M N K hp hK
  have hvm := value_multiply p (determinant D K) (determinant Dinv K) hp hdv.andE₁ hnzInv
  have hvc := congr_value p (multiply (determinant D K) (determinant Dinv K)) scalarOne hp hv1.andE₁ hmul
  refine .andI hnzInv (ZT.derive ?_)
  have eD := ZT.toZ_eq hdv.andE₂
  have eM := ZT.toZ_eq hvm.andE₂
  have eC := ZT.toZ_eq hvc.andE₂
  have e1 := ZT.toZ_eq hv1.andE₂
  rw [ZT.toZ_add] at eM
  rw [ZT.toZ_neg]
  rw [ZT.toZ_ofNat] at e1
  simp only [Q.mk_zero, map_zero] at e1
  linear_combination eC + e1 - eM - eD

/-! ## Section 3: Optimal right and left clearing matrices and universal factorizations -/

/-- Optimal `N × N` `p`-integral right clearing matrix `colClearMat p A M N := ratSmithR · W_N`. -/
def colClearMat (p A M N : PTm n) : PTm n :=
  matMul (ratSmithR p A M N) (clearDiagMat p A M N N) N N N

/-- Optimal `M × M` `p`-integral left clearing matrix `rowClearMat p A M N := W_M · ratSmithL`. -/
def rowClearMat (p A M N : PTm n) : PTm n :=
  matMul (clearDiagMat p A M N M) (ratSmithL p A M N) M M M

ipra_subst colClearMat [subst_matMul, subst_ratSmithR, subst_clearDiagMat]
ipra_subst rowClearMat [subst_matMul, subst_clearDiagMat, subst_ratSmithL]

theorem colClearMat_integral (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (colClearMat p A M N) N N :=
  integralRect_matMul p (ratSmithR p A M N) (clearDiagMat p A M N N) N N N hp
    (rat_local_smith_unimodular_right p A M N hp).andE₁ (clearDiagMat_integral p A M N N hp)

theorem rowClearMat_integral (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (rowClearMat p A M N) M M :=
  integralRect_matMul p (clearDiagMat p A M N M) (ratSmithL p A M N) M M M hp
    (clearDiagMat_integral p A M N M hp) (rat_local_smith_unimodular_left p A M N hp).andE₁

theorem colClearMat_det_val (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant (colClearMat p A M N) N) ⋏
      ZT.eq (value p (determinant (colClearMat p A M N) N)) (ZT.ofNat (clearCost p A M N)) := by
  have hRunit := unimodular_det_unit p (ratSmithR p A M N) (ratSmithRinv p A M N) N hp
    (rat_local_smith_unimodular_right p A M N hp)
  have hWdet := clearDiagMat_det_val p A M N N hp (minNat_le_right M N)
  have hvm := value_multiply p (determinant (ratSmithR p A M N) N)
    (determinant (clearDiagMat p A M N N) N) hp hRunit.andE₁ hWdet.andE₁
  have hc := congr_value p (determinant (colClearMat p A M N) N)
    (multiply (determinant (ratSmithR p A M N) N) (determinant (clearDiagMat p A M N N) N))
    hp hvm.andE₁ (determinant_matMul (Γ := Γ) (ratSmithR p A M N) (clearDiagMat p A M N N) N)
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq hvm.andE₂
  have eR := ZT.toZ_eq hRunit.andE₂
  have eW := ZT.toZ_eq hWdet.andE₂
  rw [ZT.toZ_add] at eM
  rw [eC, eM, eR, eW]
  simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

theorem rowClearMat_det_val (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant (rowClearMat p A M N) M) ⋏
      ZT.eq (value p (determinant (rowClearMat p A M N) M)) (ZT.ofNat (clearCost p A M N)) := by
  have hLunit := unimodular_det_unit p (ratSmithL p A M N) (ratSmithLinv p A M N) M hp
    (rat_local_smith_unimodular_left p A M N hp)
  have hWdet := clearDiagMat_det_val p A M N M hp (minNat_le_left M N)
  have hvm := value_multiply p (determinant (clearDiagMat p A M N M) M)
    (determinant (ratSmithL p A M N) M) hp hWdet.andE₁ hLunit.andE₁
  have hc := congr_value p (determinant (rowClearMat p A M N) M)
    (multiply (determinant (clearDiagMat p A M N M) M) (determinant (ratSmithL p A M N) M))
    hp hvm.andE₁ (determinant_matMul (Γ := Γ) (clearDiagMat p A M N M) (ratSmithL p A M N) M)
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq hvm.andE₂
  have eL := ZT.toZ_eq hLunit.andE₂
  have eW := ZT.toZ_eq hWdet.andE₂
  rw [ZT.toZ_add] at eM
  rw [eC, eM, eW, eL]
  simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

-- The row and column factors agree on the diagonal. Off it the Smith entry is zero.
private theorem clearDiagVec_mul_smithS_entry (p A M N K i j k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hk : Γ ⊢[PRAAx] lt k K) (hki : (i ≐ j) :: Γ ⊢[PRAAx] k ≐ i) :
    Γ ⊢[PRAAx] integral p
      (multiply (entry (clearDiagVec p A M N K) k) (cell (ratSmithS p A M N) i j)) := by
  let S := ratSmithS p A M N
  ipra_cases (eq_or_ne i j) as [he, hne] with [hp, hi, hj, hk]
  · have hkj := hki.eqTrans he
    have hm := lt_minNat_of_lt_both (lt_congr hki.eqSymm (.eqRefl _) hi)
      (lt_congr hkj.eqSymm (.eqRefl _) hj)
    have heq := (smithClearExpAt_lt (p := p) (A := A) hm).eqTrans
      (clearExp_congr (.eqRefl p) (cell_congr (.eqRefl S) hki hkj))
    have hr := (clearDiagVec_at p A M N K k hk).eqTrans
      (ratio_congr (.eqRefl _) heq (.eqRefl _))
    exact integral_congr (.eqRefl p) (multiply_congr hr.eqSymm (.eqRefl _))
      (clearExp_integral p (cell S i j) hp)
  · have hz := isRectDiagMat_at (isRectDiagMat_ratSmithS p A M N hp) hi hj hne
    have heq := (multiply_rationalEq_congr
      (rationalEq_refl (entry (clearDiagVec p A M N K) k)) hz).eqTrans (multiply_zero_right _)
    exact integral_congr (.eqRefl p) heq.eqSymm (integral_zero p hp)

private theorem smithS_mul_clearDiag_integral (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (matMul (ratSmithS p A M N) (clearDiagMat p A M N N) M N N) M N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp] using [AnalyticNumberTheory.Fermat.subst_prime,
    subst_integral, subst_cell, subst_matMul, subst_ratSmithS, subst_clearDiagMat]
  ipra_scope [i, j] _ _ shifting [p, A, M, N]
  have h := clearDiagVec_mul_smithS_entry p' A' M' N' N' i j j hp hi hj hj Prf.hyp0.eqSymm
  exact integral_of_rationalEq hp (wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) hi hj)
    (matMul_diag_right _ (clearDiagVec p' A' M' N' N') _ _ i j hi hj)
    (integral_congr (.eqRefl p') (multiply_commutative _ _) h)

private theorem clearDiag_mul_smithS_integral (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (matMul (clearDiagMat p A M N M) (ratSmithS p A M N) M M N) M N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp] using [AnalyticNumberTheory.Fermat.subst_prime,
    subst_integral, subst_cell, subst_matMul, subst_ratSmithS, subst_clearDiagMat]
  ipra_scope [i, j] _ _ shifting [p, A, M, N]
  exact integral_of_rationalEq hp (wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) hi hj)
    (matMul_diag_left (clearDiagVec p' A' M' N' M') _ _ _ i j hi hj)
    (clearDiagVec_mul_smithS_entry p' A' M' N' M' i j i hp hi hj hi (.eqRefl i))

theorem colClearMat_clears (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (matMul A (colClearMat p A M N) M N N) M N := by
  let L := ratSmithL p A M N
  let Linv := ratSmithLinv p A M N
  let R := ratSmithR p A M N
  let S := ratSmithS p A M N
  let W := clearDiagMat p A M N N
  have hLinvL := (rat_local_smith_unimodular_left p A M N hp).andE₂.andE₂.andE₂
  have hLinvInt' : Γ ⊢[PRAAx] integralRect p Linv M M :=
    (rat_local_smith_unimodular_left p A M N hp).andE₂.andE₁
  have hfac := rat_local_smith_factorization p A M N hp
  have heq : Γ ⊢[PRAAx] matEq (matMul A (colClearMat p A M N) M N N)
      (matMul Linv (matMul S W M N N) M M N) M N := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc A R W M N N N)
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left W M N N
      (matEq_symm (matMul_id_left (matMul A R M N N) M N))
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_left W M N N
      (matMul_congr_left (matMul A R M N N) M M N (matEq_symm hLinvL))
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left W M N N
      (matMul_assoc Linv L (matMul A R M N N) M M M N)
    have p5 : Γ ⊢[PRAAx] _ := matMul_congr_left W M N N
      (matMul_congr_right Linv M M N (matEq_symm (matMul_assoc L A R M M N N)))
    have p6 : Γ ⊢[PRAAx] _ := matMul_congr_left W M N N
      (matMul_congr_right Linv M M N (matEq_symm hfac))
    have p7 : Γ ⊢[PRAAx] _ := matMul_assoc Linv S W M M N N
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4
      (matEq_trans p5 (matEq_trans p6 p7)))))
  have hSWInt := smithS_mul_clearDiag_integral p A M N hp
  have hRHSInt := integralRect_matMul p Linv (matMul S W M N N) M M N hp hLinvInt' hSWInt
  exact integralRect_congr_matEq p _ _ M N hp (wellFormedRect_matMul _ _ _ _ _) heq hRHSInt

theorem rowClearMat_clears (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (matMul (rowClearMat p A M N) A M M N) M N := by
  let L := ratSmithL p A M N
  let R := ratSmithR p A M N
  let Rinv := ratSmithRinv p A M N
  let S := ratSmithS p A M N
  let W := clearDiagMat p A M N M
  have hRR := (rat_local_smith_unimodular_right p A M N hp).andE₂.andE₂.andE₁
  have hRinvInt : Γ ⊢[PRAAx] integralRect p Rinv N N :=
    (rat_local_smith_unimodular_right p A M N hp).andE₂.andE₁
  have hfac := rat_local_smith_factorization p A M N hp
  have heq : Γ ⊢[PRAAx] matEq (matMul (rowClearMat p A M N) A M M N)
      (matMul (matMul W S M M N) Rinv M N N) M N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_assoc W L A M M M N
    have p2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (matMul W (matMul L A M M N) M M N) M N)
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul W (matMul L A M M N) M M N) M N N
      (matEq_symm hRR)
    have p4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul W (matMul L A M M N) M M N) R Rinv M N N N)
    have p5 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv M N N
      (matMul_assoc W (matMul L A M M N) R M M N N)
    have p6 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv M N N
      (matMul_congr_right W M M N (matEq_symm hfac))
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4
      (matEq_trans p5 p6))))
  have hWSInt := clearDiag_mul_smithS_integral p A M N hp
  have hRHSInt := integralRect_matMul p (matMul W S M M N) Rinv M N N hp hWSInt hRinvInt
  exact integralRect_congr_matEq p _ _ M N hp (wellFormedRect_matMul _ _ _ _ _) heq hRHSInt

theorem colClearMat_universal_factor (p A U M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U N K)
    (hAU : Γ ⊢[PRAAx] integralRect p (matMul A U M N K) M K) :
    let Q := matMul (clearDiagInvMat p A M N N) (matMul (ratSmithRinv p A M N) U N N K) N N K
    Γ ⊢[PRAAx] integralRect p Q N K ⋏ matEq U (matMul (colClearMat p A M N) Q N N K) N K := by
  intro Q
  let L := ratSmithL p A M N
  let R := ratSmithR p A M N
  let Rinv := ratSmithRinv p A M N
  let S := ratSmithS p A M N
  let W := clearDiagMat p A M N N
  let Winv := clearDiagInvMat p A M N N
  let X := matMul Rinv U N N K
  have hLInt := (rat_local_smith_unimodular_left p A M N hp).andE₁
  have hRinvInt : Γ ⊢[PRAAx] integralRect p Rinv N N :=
    (rat_local_smith_unimodular_right p A M N hp).andE₂.andE₁
  have hRR := (rat_local_smith_unimodular_right p A M N hp).andE₂.andE₂.andE₁
  have hWW := clearDiagMat_mul_inv_right p A M N N hp
  have hfac := rat_local_smith_factorization p A M N hp
  have hSXeq : Γ ⊢[PRAAx] matEq (matMul S X M N K) (matMul L (matMul A U M N K) M M K) M K := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc S Rinv U M N N K)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left U M N K (matMul_congr_left Rinv M N N hfac)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul L A M M N) R Rinv M N N N
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_left U M N K
      (matEq_trans q3 (matEq_trans (matMul_congr_right (matMul L A M M N) M N N hRR)
        (matMul_id_right (matMul L A M M N) M N)))
    have q5 : Γ ⊢[PRAAx] _ := matMul_assoc L A U M M N K
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q4 q5))
  have hXInt : Γ ⊢[PRAAx] integralRect p X N K := integralRect_matMul p Rinv U N N K hp hRinvInt hU
  have hSXInt : Γ ⊢[PRAAx] integralRect p (matMul S X M N K) M K :=
    integralRect_congr_matEq p (matMul S X M N K) (matMul L (matMul A U M N K) M M K) M K
      hp (wellFormedRect_matMul _ _ _ _ _) hSXeq
      (integralRect_matMul p L (matMul A U M N K) M M K hp hLInt hAU)
  have hQInt : Γ ⊢[PRAAx] integralRect p Q N K := by
    refine integralRect_intro p Q N K ?_
    let p₂ := Syn.shift (Syn.shift p)
    let A₂ := Syn.shift (Syn.shift A)
    let M₂ := Syn.shift (Syn.shift M)
    let N₂ := Syn.shift (Syn.shift N)
    let K₂ := Syn.shift (Syn.shift K)
    let U₂ := Syn.shift (Syn.shift U)
    let S₂ := ratSmithS p₂ A₂ M₂ N₂
    let W₂ := clearDiagMat p₂ A₂ M₂ N₂ N₂
    let X₂ := matMul (ratSmithRinv p₂ A₂ M₂ N₂) U₂ N₂ N₂ K₂
    let Δ := lt (var 0) K₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
        AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
    have hX₂ : Δ ⊢[PRAAx] integralRect p₂ X₂ N₂ K₂ := by
      simpa only [Δ, p₂, A₂, M₂, N₂, K₂, U₂, X₂, X, Rinv, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, subst_matMul, subst_ratSmithRinv, Syn.shift] using hXInt.shift.shift.wk.wk
    have hSX₂ : Δ ⊢[PRAAx] integralRect p₂ (matMul S₂ X₂ M₂ N₂ K₂) M₂ K₂ := by
      simpa only [Δ, p₂, A₂, M₂, N₂, K₂, U₂, S₂, X₂, S, X, Rinv, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, subst_matMul, subst_ratSmithS, subst_ratSmithRinv, Syn.shift] using
        hSXInt.shift.shift.wk.wk
    have hmul : Δ ⊢[PRAAx] _ := matMul_diag_left (diagInvVec W₂ N₂) X₂ N₂ K₂
      (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hwf : Δ ⊢[PRAAx] RationalNormalForm.wellFormed
        (cell (matMul (clearDiagInvMat p₂ A₂ M₂ N₂ N₂) X₂ N₂ N₂ K₂) (var 1) (var 0)) :=
      wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) Prf.hyp1 Prf.hyp0
    have hdv : Δ ⊢[PRAAx] entry (diagInvVec W₂ N₂) (var 1) ≐
        reciprocal (ratio p₂ (smithClearExpAt p₂ A₂ M₂ N₂ (var 1)) zero) :=
      (diagInvVec_at W₂ N₂ (var 1) Prf.hyp1).eqTrans (reciprocal_congr
        ((diagMat_diag N₂ (clearDiagVec p₂ A₂ M₂ N₂ N₂) (var 1) (var 1) Prf.hyp1 Prf.hyp1 (.eqRefl _)).eqTrans
          (clearDiagVec_at p₂ A₂ M₂ N₂ N₂ (var 1) Prf.hyp1)))
    have hXcell := integralRect_at hX₂ Prf.hyp1 Prf.hyp0
    have hintCell : Δ ⊢[PRAAx] integral p₂
        (cell (matMul (clearDiagInvMat p₂ A₂ M₂ N₂ N₂) X₂ N₂ N₂ K₂) (var 1) (var 0)) := by
      refine .orE (lt_or_le (var 1) (minNat M₂ N₂)) ?_ ?_
      · let Δlt := lt (var 1) (minNat M₂ N₂) :: Δ
        have h1M : Δlt ⊢[PRAAx] lt (var 1) M₂ :=
          lt_of_lt_of_le Prf.hyp0 (minNat_le_left M₂ N₂)
        have h1N : Δlt ⊢[PRAAx] lt (var 1) N₂ := Prf.hyp1.wk
        have hSXcell := integralRect_at hSX₂.wk h1M Prf.hyp0.wk
        have hSXeqCell := matMul_rectDiag_left_lt S₂ X₂ M₂ N₂ K₂ (var 1) (var 0)
          (isRectDiagMat_ratSmithS p₂ A₂ M₂ N₂ hp₂.wk) h1M h1N Prf.hyp0.wk
        have hMulInt := integral_of_rationalEq hp₂.wk
          (multiply_guard (cell S₂ (var 1) (var 1)) (cell X₂ (var 1) (var 0)))
          (RationalDivision.rationalEq_symm hSXeqCell) hSXcell
        have hClearInt := integral_recip_clearExp_mul p₂ (cell S₂ (var 1) (var 1))
          (cell X₂ (var 1) (var 0)) hp₂.wk hXcell.wk hMulInt
        have hr : Δlt ⊢[PRAAx] entry (diagInvVec W₂ N₂) (var 1) ≐
            reciprocal (ratio p₂ (clearExp p₂ (cell S₂ (var 1) (var 1))) zero) :=
          hdv.wk.eqTrans (reciprocal_congr (ratio_congr (.eqRefl _) (smithClearExpAt_lt Prf.hyp0) (.eqRefl _)))
        have hProdInt := integral_congr (.eqRefl p₂) (multiply_congr hr (.eqRefl _)).eqSymm hClearInt
        exact integral_of_rationalEq hp₂.wk hwf.wk hmul.wk hProdInt
      · let Δge := le (minNat M₂ N₂) (var 1) :: Δ
        have hr : Δge ⊢[PRAAx] entry (diagInvVec W₂ N₂) (var 1) ≐ reciprocal (ratio p₂ zero zero) :=
          hdv.wk.eqTrans (reciprocal_congr (ratio_congr (.eqRefl _) (smithClearExpAt_ge Prf.hyp0) (.eqRefl _)))
        have hRecInt := integral_congr (.eqRefl p₂) hr.eqSymm (integral_recip_ratio_zero_zero p₂ hp₂.wk)
        have hProdInt := integral_multiply p₂ _ _ hp₂.wk hRecInt hXcell.wk
        exact integral_of_rationalEq hp₂.wk hwf.wk hmul.wk hProdInt
    simpa only [Δ, p₂, A₂, M₂, N₂, K₂, U₂, W₂, X₂, Q, Winv, X, Rinv, Syn.shift, subst_matMul,
      subst_clearDiagInvMat, subst_ratSmithRinv] using hintCell
  have hUeq : Γ ⊢[PRAAx] matEq U (matMul (colClearMat p A M N) Q N N K) N K := by
    have t1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left U N K)
    have t2 : Γ ⊢[PRAAx] _ := matMul_congr_left U N N K (matEq_symm hRR)
    have t3 : Γ ⊢[PRAAx] _ := matMul_assoc R Rinv U N N N K
    have t4 : Γ ⊢[PRAAx] _ := matMul_congr_right R N N K (matEq_symm (matMul_id_left X N K))
    have t5 : Γ ⊢[PRAAx] _ := matMul_congr_right R N N K (matMul_congr_left X N N K (matEq_symm hWW))
    have t6 : Γ ⊢[PRAAx] _ := matMul_congr_right R N N K (matMul_assoc W Winv X N N N K)
    have t7 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc R W Q N N N K)
    exact matEq_trans t1 (matEq_trans t2 (matEq_trans t3 (matEq_trans t4
      (matEq_trans t5 (matEq_trans t6 t7)))))
  exact .andI hQInt hUeq

theorem colClearMat_optimal (p A U M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U N N) (hdetU : Γ ⊢[PRAAx] nonzero (determinant U N))
    (hAU : Γ ⊢[PRAAx] integralRect p (matMul A U M N N) M N) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p A M N)) (value p (determinant U N)) := by
  have hfac := colClearMat_universal_factor p A U M N N hp hU hAU
  let Q := matMul (clearDiagInvMat p A M N N) (matMul (ratSmithRinv p A M N) U N N N) N N N
  have hdetEq : Γ ⊢[PRAAx] rationalEq (determinant U N)
      (multiply (determinant (colClearMat p A M N) N) (determinant Q N)) :=
    rationalEq_trans (determinant_congr_matEq U (matMul (colClearMat p A M N) Q N N N) N hfac.andE₂)
      (determinant_matMul (Γ := Γ) (colClearMat p A M N) Q N)
  have hnzProd := nonzero_of_rationalEq hdetU (rationalEq_symm hdetEq)
  have hnzQ : Γ ⊢[PRAAx] nonzero (determinant Q N) :=
    ((nonzero_multiply_iff (determinant (colClearMat p A M N) N) (determinant Q N)).iffMp hnzProd).andE₂
  have hCdet := colClearMat_det_val p A M N hp
  have hvm := value_multiply p (determinant (colClearMat p A M N) N) (determinant Q N)
    hp hCdet.andE₁ hnzQ
  have hvc := congr_value p (determinant U N)
    (multiply (determinant (colClearMat p A M N) N) (determinant Q N)) hp hvm.andE₁ hdetEq
  have hQnonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant Q N)) :=
    integral_nonnegative p Q N hp (integralMatrix_of_integralRect hfac.andE₁)
  have hsumLe := zle_add (zle_refl (ZT.ofNat (clearCost p A M N))) hQnonneg
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (clearCost p A M N) + ZT.ofNat zero)
      (ZT.ofNat (clearCost p A M N)) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add]
    simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  have hR : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (clearCost p A M N) + value p (determinant Q N))
      (value p (determinant U N)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hCdet.andE₂
    have e2 := ZT.toZ_eq hvm.andE₂
    have e3 := ZT.toZ_eq hvc.andE₂
    rw [ZT.toZ_add] at e2 ⊢
    linear_combination -e1 - e2 - e3
  exact zle_congr hL hR hsumLe

theorem rowClearMat_universal_factor (p A K P M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] integralRect p K P M)
    (hKA : Γ ⊢[PRAAx] integralRect p (matMul K A P M N) P N) :
    let Q := matMul (matMul K (ratSmithLinv p A M N) P M M) (clearDiagInvMat p A M N M) P M M
    Γ ⊢[PRAAx] integralRect p Q P M ⋏ matEq K (matMul Q (rowClearMat p A M N) P M M) P M := by
  intro Q
  let L := ratSmithL p A M N
  let Linv := ratSmithLinv p A M N
  let R := ratSmithR p A M N
  let S := ratSmithS p A M N
  let W := clearDiagMat p A M N M
  let Winv := clearDiagInvMat p A M N M
  let Y := matMul K Linv P M M
  have hRInt := (rat_local_smith_unimodular_right p A M N hp).andE₁
  have hLinvInt : Γ ⊢[PRAAx] integralRect p Linv M M :=
    (rat_local_smith_unimodular_left p A M N hp).andE₂.andE₁
  have hWW := clearDiagMat_mul_inv_left p A M N M hp
  have hfac := rat_local_smith_factorization p A M N hp
  have hYSeq : Γ ⊢[PRAAx] matEq (matMul Y S P M N) (matMul (matMul K A P M N) R P N N) P N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_right Y P M N hfac
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Y (matMul L A M M N) R P M N N)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc K Linv (matMul L A M M N) P M M N
    have q4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Linv L A M M M N)
    have q5 : Γ ⊢[PRAAx] _ := matMul_congr_left A M M N
      (rat_local_smith_unimodular_left p A M N hp).andE₂.andE₂.andE₂
    have q6 : Γ ⊢[PRAAx] _ := matMul_id_left A M N
    have qMid : Γ ⊢[PRAAx] matEq (matMul Y (matMul L A M M N) P M N) (matMul K A P M N) P N :=
      matEq_trans q3 (matMul_congr_right K P M N (matEq_trans q4 (matEq_trans q5 q6)))
    exact matEq_trans q1 (matEq_trans q2 (matMul_congr_left R P N N qMid))
  have hYInt : Γ ⊢[PRAAx] integralRect p Y P M := integralRect_matMul p K Linv P M M hp hK hLinvInt
  have hYSInt : Γ ⊢[PRAAx] integralRect p (matMul Y S P M N) P N :=
    integralRect_congr_matEq p (matMul Y S P M N) (matMul (matMul K A P M N) R P N N) P N
      hp (wellFormedRect_matMul _ _ _ _ _) hYSeq
      (integralRect_matMul p (matMul K A P M N) R P N N hp hKA hRInt)
  have hQInt : Γ ⊢[PRAAx] integralRect p Q P M := by
    refine integralRect_intro p Q P M ?_
    let p₂ := Syn.shift (Syn.shift p)
    let A₂ := Syn.shift (Syn.shift A)
    let K₂ := Syn.shift (Syn.shift K)
    let P₂ := Syn.shift (Syn.shift P)
    let M₂ := Syn.shift (Syn.shift M)
    let N₂ := Syn.shift (Syn.shift N)
    let S₂ := ratSmithS p₂ A₂ M₂ N₂
    let W₂ := clearDiagMat p₂ A₂ M₂ N₂ M₂
    let Y₂ := matMul K₂ (ratSmithLinv p₂ A₂ M₂ N₂) P₂ M₂ M₂
    let Δ := lt (var 0) M₂ :: lt (var 1) P₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
        AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
    have hY₂ : Δ ⊢[PRAAx] integralRect p₂ Y₂ P₂ M₂ := by
      simpa only [Δ, p₂, A₂, K₂, P₂, M₂, N₂, Y₂, Y, Linv, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, subst_matMul, subst_ratSmithLinv, Syn.shift] using hYInt.shift.shift.wk.wk
    have hYS₂ : Δ ⊢[PRAAx] integralRect p₂ (matMul Y₂ S₂ P₂ M₂ N₂) P₂ N₂ := by
      simpa only [Δ, p₂, A₂, K₂, P₂, M₂, N₂, S₂, Y₂, S, Y, Linv, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, subst_matMul, subst_ratSmithS, subst_ratSmithLinv, Syn.shift] using
        hYSInt.shift.shift.wk.wk
    have hmul : Δ ⊢[PRAAx] _ := matMul_diag_right Y₂ (diagInvVec W₂ M₂) P₂ M₂
      (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hwf : Δ ⊢[PRAAx] RationalNormalForm.wellFormed
        (cell (matMul Y₂ (clearDiagInvMat p₂ A₂ M₂ N₂ M₂) P₂ M₂ M₂) (var 1) (var 0)) :=
      wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) Prf.hyp1 Prf.hyp0
    have hdv : Δ ⊢[PRAAx] entry (diagInvVec W₂ M₂) (var 0) ≐
        reciprocal (ratio p₂ (smithClearExpAt p₂ A₂ M₂ N₂ (var 0)) zero) :=
      (diagInvVec_at W₂ M₂ (var 0) Prf.hyp0).eqTrans (reciprocal_congr
        ((diagMat_diag M₂ (clearDiagVec p₂ A₂ M₂ N₂ M₂) (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl _)).eqTrans
          (clearDiagVec_at p₂ A₂ M₂ N₂ M₂ (var 0) Prf.hyp0)))
    have hYcell := integralRect_at hY₂ Prf.hyp1 Prf.hyp0
    have hintCell : Δ ⊢[PRAAx] integral p₂
        (cell (matMul Y₂ (clearDiagInvMat p₂ A₂ M₂ N₂ M₂) P₂ M₂ M₂) (var 1) (var 0)) := by
      refine .orE (lt_or_le (var 0) (minNat M₂ N₂)) ?_ ?_
      · let Δlt := lt (var 0) (minNat M₂ N₂) :: Δ
        have h0M : Δlt ⊢[PRAAx] lt (var 0) M₂ := Prf.hyp0.wk
        have h0N : Δlt ⊢[PRAAx] lt (var 0) N₂ :=
          lt_of_lt_of_le Prf.hyp0 (minNat_le_right M₂ N₂)
        have hYScell := integralRect_at hYS₂.wk Prf.hyp1.wk h0N
        have hYSeqCell := matMul_rectDiag_right_lt Y₂ S₂ P₂ M₂ N₂ (var 1) (var 0)
          (isRectDiagMat_ratSmithS p₂ A₂ M₂ N₂ hp₂.wk) Prf.hyp1.wk h0N h0M
        have hMulInt := integral_of_rationalEq hp₂.wk
          (multiply_guard (cell Y₂ (var 1) (var 0)) (cell S₂ (var 0) (var 0)))
          (RationalDivision.rationalEq_symm hYSeqCell) hYScell
        have hClearInt := integral_mul_recip_clearExp p₂ (cell Y₂ (var 1) (var 0))
          (cell S₂ (var 0) (var 0)) hp₂.wk hYcell.wk hMulInt
        have hr : Δlt ⊢[PRAAx] entry (diagInvVec W₂ M₂) (var 0) ≐
            reciprocal (ratio p₂ (clearExp p₂ (cell S₂ (var 0) (var 0))) zero) :=
          hdv.wk.eqTrans (reciprocal_congr (ratio_congr (.eqRefl _) (smithClearExpAt_lt Prf.hyp0) (.eqRefl _)))
        have hProdInt := integral_congr (.eqRefl p₂) (multiply_congr (.eqRefl _) hr).eqSymm hClearInt
        exact integral_of_rationalEq hp₂.wk hwf.wk hmul.wk hProdInt
      · let Δge := le (minNat M₂ N₂) (var 0) :: Δ
        have hr : Δge ⊢[PRAAx] entry (diagInvVec W₂ M₂) (var 0) ≐ reciprocal (ratio p₂ zero zero) :=
          hdv.wk.eqTrans (reciprocal_congr (ratio_congr (.eqRefl _) (smithClearExpAt_ge Prf.hyp0) (.eqRefl _)))
        have hRecInt := integral_congr (.eqRefl p₂) hr.eqSymm (integral_recip_ratio_zero_zero p₂ hp₂.wk)
        have hProdInt := integral_multiply p₂ _ _ hp₂.wk hYcell.wk hRecInt
        exact integral_of_rationalEq hp₂.wk hwf.wk hmul.wk hProdInt
    simpa only [Δ, p₂, A₂, K₂, P₂, M₂, N₂, W₂, Y₂, Q, Winv, Y, Linv, Syn.shift, subst_matMul,
      subst_clearDiagInvMat, subst_ratSmithLinv] using hintCell
  have hKeq : Γ ⊢[PRAAx] matEq K (matMul Q (rowClearMat p A M N) P M M) P M := by
    have hLinvL := (rat_local_smith_unimodular_left p A M N hp).andE₂.andE₂.andE₂
    have s1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right K P M)
    have s2 : Γ ⊢[PRAAx] _ := matMul_congr_right K P M M (matEq_symm hLinvL)
    have s3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc K Linv L P M M M)
    have s4 : Γ ⊢[PRAAx] _ := matMul_congr_left L P M M (matEq_symm (matMul_id_right Y P M))
    have s5 : Γ ⊢[PRAAx] _ := matMul_congr_left L P M M (matMul_congr_right Y P M M (matEq_symm hWW))
    have s6 : Γ ⊢[PRAAx] _ := matMul_congr_left L P M M (matEq_symm (matMul_assoc Y Winv W P M M M))
    have s7 : Γ ⊢[PRAAx] _ := matMul_assoc Q W L P M M M
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
      (matEq_trans s5 (matEq_trans s6 s7)))))
  exact .andI hQInt hKeq

theorem clearCost_le_det_val_of_left_integral (p A K M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] integralRect p K M M) (hdetK : Γ ⊢[PRAAx] nonzero (determinant K M))
    (hKA : Γ ⊢[PRAAx] integralRect p (matMul K A M M N) M N) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p A M N)) (value p (determinant K M)) := by
  have hfac := rowClearMat_universal_factor p A K M M N hp hK hKA
  let Q := matMul (matMul K (ratSmithLinv p A M N) M M M) (clearDiagInvMat p A M N M) M M M
  have hdetEq : Γ ⊢[PRAAx] rationalEq (determinant K M)
      (multiply (determinant Q M) (determinant (rowClearMat p A M N) M)) :=
    rationalEq_trans (determinant_congr_matEq K (matMul Q (rowClearMat p A M N) M M M) M hfac.andE₂)
      (determinant_matMul (Γ := Γ) Q (rowClearMat p A M N) M)
  have hnzProd := nonzero_of_rationalEq hdetK (rationalEq_symm hdetEq)
  have hnzQ : Γ ⊢[PRAAx] nonzero (determinant Q M) :=
    ((nonzero_multiply_iff (determinant Q M) (determinant (rowClearMat p A M N) M)).iffMp hnzProd).andE₁
  have hRdet := rowClearMat_det_val p A M N hp
  have hvm := value_multiply p (determinant Q M) (determinant (rowClearMat p A M N) M)
    hp hnzQ hRdet.andE₁
  have hvc := congr_value p (determinant K M)
    (multiply (determinant Q M) (determinant (rowClearMat p A M N) M)) hp hvm.andE₁ hdetEq
  have hQnonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant Q M)) :=
    integral_nonnegative p Q M hp (integralMatrix_of_integralRect hfac.andE₁)
  have hsumLe := zle_add hQnonneg (zle_refl (ZT.ofNat (clearCost p A M N)))
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + ZT.ofNat (clearCost p A M N))
      (ZT.ofNat (clearCost p A M N)) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add]
    simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  have hR : Γ ⊢[PRAAx] ZT.eq (value p (determinant Q M) + ZT.ofNat (clearCost p A M N))
      (value p (determinant K M)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hRdet.andE₂
    have e2 := ZT.toZ_eq hvm.andE₂
    have e3 := ZT.toZ_eq hvc.andE₂
    rw [ZT.toZ_add] at e2 ⊢
    linear_combination -e1 - e2 - e3
  exact zle_congr hL hR hsumLe

#print axioms integral_recip_clearExp_mul
#print axioms matMul_rectDiag_left_lt
#print axioms matMul_rectDiag_right_lt
#print axioms clearDiagMat_det_val
#print axioms clearDiagInvMat_det_val
#print axioms colClearMat_integral
#print axioms colClearMat_det_val
#print axioms colClearMat_clears
#print axioms colClearMat_universal_factor
#print axioms colClearMat_optimal
#print axioms rowClearMat_integral
#print axioms rowClearMat_det_val
#print axioms rowClearMat_clears
#print axioms rowClearMat_universal_factor
#print axioms clearCost_le_det_val_of_left_integral

end LeanProofs.IPRA.Analysis.RationalLocalClearing
