import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDeterminantIteration
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDeterminantLocalTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRankSolver
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarComposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CorrectedGainAndEmbeddingFees
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors

/-! # Local lattice conjugation, diagonal division, cell pricing, and signed bounds

Extracts and generalizes to arbitrary arity `n` strictly outside `GRH/` with
zero `GRH/` imports:
1. `localAction`, `localAction_determinant_eq`, `localLatticeTest`,
   `localLattice_sound`, `localLatticeRow`, `localLatticeChecks`,
   `localLattice_bound`, and `localLattice_signed` (`TerminalLocalLattice`).
2. `total_one_eq_sum`, `localProfileTest`, `localProfile_original`,
   `localProfile_sound`, and `localProfile_corrected` (`TerminalLocalProfile`).
3. `localDivision_entry` and `localDivision_integral_at` (`TerminalLocalDivision`).
4. `localNewtonExtra`, `localNewton_cover`, `localTargets`, `localTarget_at`,
   `localFee_price`, `localFeeChecks`, and `localFee_charges` (`TerminalLocalFees`).
5. `localCell_bit`, `localCellPrice`, `localCellLine`, `localCellPriced`,
   `localCell_at_entry`, `localCell_integral_action`, `localCellChecks`, and
   `localCells_checked` (`TerminalLocalCells`).
6. `localBasis`, `localConjugate`, `localEmbedded`, `localConjugate_cell_eq`,
   `localConjugate_change_basis`, `localConjugateProgram`,
   `localConjugateProgram_read`, `localConjugationTests`,
   `localConjugation_checked`, and `localConjugation_signedBounds`
   (`TerminalLocalConjugation` + `correctedGain_signedBounds`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.LocalLatticeConjugationAndCells

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (correctedGainTests correctedGain_signedBounds embedding_averaged embeddingRows
   valuation_nonneg_outside)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals
  (delta_equal delta_unequal)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (matrixProduct product_lookup scalarDot scalar_body_at subst_matrixProduct)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (reciprocal reciprocal_identity)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qmul_congr qmul_zero_left)
open _root_.LeanProofs.IPRA.Analysis.GaussianReciprocalHorner
  (qmul_associative qmul_one_right)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarDeterminant
  (scalarDet scalar_det_canonical scalar_det_congr)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarDeterminantMultiplication
  (scalar_det_multiply)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarDiagonalDeterminant
  (diagonal_dot weight_upper)
open _root_.LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant
  (recode recode_congr subst_recode)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq rationalEq_congr)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic
  (guard_congr multiply multiply_guard select_one select_zero)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantIteration
  (iterate subst_iterate valuations)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantLocalTest (active of_active)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
  (denominator_valuation_zero determinant_integral integral integralMatrix integralRow)
open _root_.LeanProofs.IPRA.Analysis.RationalFullRankSolver
  (equation full solve subst_full subst_solve)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (embed embed_canonical embed_congr embed_eq_iff embed_multiply embed_zero)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers (transfer)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixProductDeterminant
  (determinant_product product product_cell product_cell_embedding subst_product)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPlaceIntegralCertificate
  (denominatorBit denominatorSyntax denominator_bit_sound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (agreementBit agreementSyntax agreement_sound)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding
  (canonical_equal_of_embedding)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeDiagonal
  (diagonal factor lookup ratio_one subst_diagonal subst_factor valuation)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeFactors (factors)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (congr_value nonzero ratio subst_nonzero subst_value value value_multiply value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalRowSpanGaussianEmbedding
  (matrix matrix_lookup matrix_shape subst_matrix)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarComposition (entry)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding
  (determinant determinant_embedding subst_determinant)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric
  (denominatorOf numeratorOf subst_denominatorOf)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedPower (operator subst_operator)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (signedBounds signedCap)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid
  (scalarAt subst_scalarAt)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingMean (total)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource
  (fees fees_at)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainFold (weighted)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrice (at_variable)
open _root_.LeanProofs.IPRA.Foundations.BoundedSyntax (bounded_reflection formula)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open _root_.LeanProofs.IPRA.IntOrder (zle_congr)
open _root_.LeanProofs.IPRA.SumTactics (inst2_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Local lattice action & determinant cancellation (`TerminalLocalLattice`)
-- ============================================================================

def localAction (X B Y m : PTm n) : Fm PTm n :=
  rank (matrix B m m) m m ≐ m ⋏
    agreementBit (matrixProduct (matrix X m m) (matrix B m m) m)
      (matrixProduct (matrix B m m) (matrix Y m m) m) m ≐ one

theorem localAction_determinant_eq (X B Y m : PTm n) (h : Γ ⊢[PRAAx] localAction X B Y m) :
    Γ ⊢[PRAAx] rationalEq (determinant Y m) (determinant X m) := by
  let b := scalarDet (matrix B m m) m
  have hn := _root_.LeanProofs.IPRA.Analysis.GaussianScalarDeterminantFullRank.scalar_det_nonzero_of_rank
    _ _ (matrix_shape B m m) h.andE₁
  have inv := reciprocal_identity b
    (_root_.LeanProofs.IPRA.Analysis.GaussianRationalFiniteRoots.norm_positive_of_nonzero b
      (scalar_det_canonical _ _) hn)
  have cancel (Z : PTm n) : Γ ⊢[PRAAx]
      qmul (qmul (scalarDet Z m) b) (reciprocal b) ≐ scalarDet Z m :=
    (qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) inv).eqTrans
      (qmul_one_right _ (scalar_det_canonical _ _)))
  have e := scalar_det_congr _ _ _ (agreement_sound _ _ _ h.andE₂)
  have equal : Γ ⊢[PRAAx] qmul (scalarDet (matrix Y m m) m) b ≐ qmul (scalarDet (matrix X m m) m) b :=
    (qmul_commutative _ _).eqTrans ((scalar_det_multiply _ _ _).eqSymm.eqTrans
      (e.eqSymm.eqTrans (scalar_det_multiply _ _ _)))
  have det := (cancel (matrix Y m m)).eqSymm.eqTrans
    ((qmul_congr equal (.eqRefl _)).eqTrans (cancel (matrix X m m)))
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding Y m).eqTrans
    (det.eqTrans (determinant_embedding X m).eqSymm))

def localLatticeTest (A m p S B Y : PTm n) (e : ZT n) : Fm PTm n :=
  localAction (iterate A m (ratio p e.pos e.neg) S) B Y m ⋏ denominatorBit p Y m ≐ one

theorem localLattice_sound (A m p S B Y : PTm n) (e : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) (h : Γ ⊢[PRAAx] localLatticeTest A m p S B Y e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p (determinant A m))) (ZT.ofNat m * e) := by
  let v := value p (determinant Y m)
  have hv := denominator_valuation_zero p (determinant Y m) hp
    (determinant_integral p Y m hp (denominator_bit_sound _ _ _ h.andE₂))
  have integral : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v := by
    change Γ ⊢[PRAAx] le (zero + v.neg) (v.pos + zero)
    exact le_congr ((zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)
  have power := valuations A m p e.pos e.neg S hp hn
  have eq := congr_value p _ _ hp power.andE₁ (localAction_determinant_eq _ _ _ _ h.andE₁)
  have val_eq : ZT.toZ Γ v = ZT.toZ Γ (ZT.ofNat m * e + ZT.ofNat S * value p (determinant A m)) :=
    (ZT.toZ_eq eq.andE₂).trans (ZT.toZ_eq power.andE₂)
  ipra_zle zsl integral with -val_eq

def localLatticeRow (A m T W S p : PTm n) : Fm PTm n :=
  let e := signedCap T p
  active p (determinant A m) e ⟶
    (_root_.LeanProofs.IPRA.Analysis.RationalDeterminantIteration.test A m p e.pos e.neg S ⋎
      localLatticeTest A m p S (fstT (entry W p)) (sndT (entry W p)) e)

def localLatticeChecks (A m T W C S : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    localLatticeRow (Syn.shift A) (Syn.shift m) (Syn.shift T) (Syn.shift W) (Syn.shift S) (var 0))

theorem localLattice_bound (A m T W S p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m)) (h : Γ ⊢[PRAAx] localLatticeRow A m T W S p) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p (determinant A m))) (ZT.ofNat m * signedCap T p) := by
  refine of_active _ _ _ _ _ hp (.impI ?_)
  ipra_cases (h.wk.impE Prf.hyp0) as [direct, lattice]
  · exact _root_.LeanProofs.IPRA.Analysis.RationalDeterminantIteration.sound
      _ _ _ _ _ _ hp.wk.wk hn.wk.wk direct
  · exact localLattice_sound _ _ _ _ _ _ _ hp.wk.wk hn.wk.wk lattice

theorem localLattice_signed (A m T W C S : PTm n) (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (h : Γ ⊢[PRAAx] localLatticeChecks A m T W C S) :
    Γ ⊢[PRAAx] signedBounds T C (determinant A m) S m := by
  unfold signedBounds
  ipra_enter [hi, hp] with [hn] using [subst_nonzero, subst_determinant]
  have hr := (h.allOpen.wk.wk.impE hi).impE hp
  simpa only [Syn.shift, subst_determinant] using localLattice_bound _ _ _ _ _ _ hp hn hr

-- ============================================================================
-- Section 2: Nonsplit local profiles (`TerminalLocalProfile`)
-- ============================================================================

theorem total_one_eq_sum (V : ZB) (m y : PTm n) :
    ZT.toZ Γ (total V one m y) = ZT.toZ Γ (V.sum m y) := by
  apply ZB.toZ_sum_congr
  ipra_enter [_hi]
  apply ZT.derive
  simp only [weighted, ZB.toZ_val, inst2_mul]
  have h (i z : PTm (n + 1)) : inst2 one i z = one := by
    simp only [inst2, one, PTm.subst_succ, PTm.subst_zero]
  simp only [h, Q.mk_mul, Q.mk_one, mul_one]

def localProfileTest (D : ZB) (p A m F B Y y : PTm n) : Fm PTm n :=
  localAction (operator A m F) B Y m ⋏ denominatorBit p (product (diagonal D p m y) Y m) m ≐ one

theorem localProfile_original (p A m F B Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (act : Γ ⊢[PRAAx] localAction (operator A m F) B Y m) :
    Γ ⊢[PRAAx] nonzero (determinant Y m) ⋏
      ZT.eq (value p (determinant Y m)) (ZT.ofNat F * value p (determinant A m)) := by
  have power := valuations A m p zero zero F hp hn
  have base : Γ ⊢[PRAAx] determinant (operator A m F) m ≐
      determinant (iterate A m (ratio p zero zero) F) m := by
    unfold operator
    ipra_rw [ratio_one p] using [subst_determinant, subst_iterate]
  have e := rationalEq_congr (.eqRefl _) base (localAction_determinant_eq _ _ _ _ act)
  have v := congr_value p _ _ hp power.andE₁ e
  refine .andI v.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq v.andE₂, ZT.toZ_eq power.andE₂]
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [ZT.toZ, Q.mk_zero, map_zero]
  ring

private theorem det_integral_nonneg (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] denominatorBit p A m ≐ one) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant A m)) := by
  have hv := denominator_valuation_zero p (determinant A m) hp
    (determinant_integral p A m hp (denominator_bit_sound _ _ _ h))
  let v := value p (determinant A m)
  change Γ ⊢[PRAAx] le (zero + v.neg) (v.pos + zero)
  exact le_congr ((zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)

theorem localProfile_sound (D : ZB) (p A m F B Y y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (h : Γ ⊢[PRAAx] localProfileTest D p A m F B Y y) :
    Γ ⊢[PRAAx] zle (D.sum m y) (ZT.ofNat F * value p (determinant A m)) := by
  let X := diagonal D p m y
  have shift := valuation D p m y hp
  have start := localProfile_original p A m F B Y hp hn h.andE₁
  have mul := value_multiply p (determinant X m) (determinant Y m) hp shift.andE₁ start.andE₁
  have v := congr_value p _ _ hp mul.andE₁ (determinant_product X Y m)
  have bound := det_integral_nonneg p (product X Y m) m hp h.andE₂
  have e : Γ ⊢[PRAAx] ZT.eq (value p (determinant (product X Y m) m))
      (-(D.sum m y) + ZT.ofNat F * value p (determinant A m)) := by
    apply ZT.derive
    rw [ZT.toZ_eq v.andE₂, ZT.toZ_eq mul.andE₂, ZT.toZ_add, ZT.toZ_eq start.andE₂,
      ZT.toZ_add, ZT.toZ_eq shift.andE₂]
  ipra_zle zsl bound with -ZT.toZ_eq e

theorem localProfile_corrected (D E : ZB) (p A m F B Y y : PTm n) (g : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (h : Γ ⊢[PRAAx] localProfileTest D p A m F B Y y)
    (paid : Γ ⊢[PRAAx] embeddingRows D E one m y (ZT.ofNat F * g)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (m * F) * value p (determinant A m)))
      (ZT.ofNat m * (total E one m y - ZT.ofNat (m * F) * g)) := by
  have sum := embedding_averaged D E one m y _ paid
  have e : Γ ⊢[PRAAx] zle (ZT.ofNat m * (ZT.ofNat F * g)) (D.sum m y + total E one m y) :=
    zle_congr (by simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq (sum_one_body (Γ := Γ) m y)])
      (by rw [ZT.toZ_add, ZT.toZ_add, total_one_eq_sum]) sum
  have bound := localProfile_sound _ _ _ _ _ _ _ _ hp hn h
  ipra_zle 𝔞 m * zsl e + 𝔞 m * zsl bound

-- ============================================================================
-- Section 3: Diagonal row division (`TerminalLocalDivision`)
-- ============================================================================

private theorem diag_cell_same (D : ZB) (p m y i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (matrix (diagonal D p m y) m m) i k ≐
      cell (_root_.LeanProofs.IPRA.Analysis.GaussianScalarDiagonalDeterminant.diagonal
        (embed (factor D p i y)) m m) i k := by
  refine (lookup _ _ _ _ _ _ hi hk).eqTrans
    (Prf.eqTrans ?_ (_root_.LeanProofs.IPRA.Analysis.RationalScalarComposition.entry
      _ _ _ _ hi hk).eqSymm)
  ipra_by_cases e : i ≐ k with *
  · exact (embed_congr (select_one _ _ _ (eqb_of_eq e))).eqTrans
      ((qmul_congr (delta_equal _ _ e) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ (embed_canonical _)))).eqSymm
  · exact ((embed_congr (select_zero _ _ _ (eqb_of_ne e))).eqTrans embed_zero).eqTrans
      ((qmul_congr (delta_unequal _ _ e) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

private theorem diag_dot (D : ZB) (p m y Y i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] scalarDot (matrix (diagonal D p m y) m m) Y m i j ≐
      scalarDot (_root_.LeanProofs.IPRA.Analysis.GaussianScalarDiagonalDeterminant.diagonal
        (embed (factor D p i y)) m m) Y m i j := by
  unfold scalarDot
  apply _root_.LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hi] using [subst_matrix, subst_diagonal, subst_factor]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (diag_cell_same D _ _ _ _ _ hi hk) (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem localDivision_entry (D : ZB) (p m y Y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (product (diagonal D p m y) Y m) i j ≐
      multiply (factor D p i y) (cell Y i j) := by
  have guard := guard_congr (product_cell (diagonal D p m y) Y m i j hi hj)
    (_root_.LeanProofs.IPRA.Analysis.RationalFiniteSum.sum_well_formed _ _ _)
  apply canonical_equal_of_embedding _ _ guard (multiply_guard _ _)
  refine (product_cell_embedding _ _ _ _ _ hi hj).eqTrans ((product_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  refine (diag_dot D p m y (matrix Y m m) i j hi).eqTrans ((diagonal_dot _ _ _ _ _ _ hi).eqTrans ?_)
  exact (qmul_congr (weight_upper _ _ _ hi) (matrix_lookup _ _ _ _ _ hi hj)).eqTrans
    (embed_multiply _ _).eqSymm

theorem localDivision_integral_at (D : ZB) (p m y Y i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] nonzero (cell Y i j) ⟶ zle (D.val i y) (value p (cell Y i j))) :
    Γ ⊢[PRAAx] integral p (cell (product (diagonal D p m y) Y m) i j) := by
  refine transfer _ (localDivision_entry _ _ _ _ _ _ _ hi hj) ?_
  apply _root_.LeanProofs.IPRA.Analysis.RationalPrimeIntegralSum.integral_of_nonnegative
    _ _ hp (multiply_guard _ _)
  ipra_enter [hn] with [hp, h]
  have right := (factors _ _ hn).andE₂
  have rate := value_ratio p (inst2 D.neg i y) (inst2 D.pos i y) hp
  have prod := value_multiply p (factor D p i y) (cell Y i j) hp rate.andE₁ right
  have e : (nonzero (multiply (factor D p i y) (cell Y i j)) :: Γ) ⊢[PRAAx]
      ZT.eq (value p (multiply (factor D p i y) (cell Y i j)))
      (-(D.val i y) + value p (cell Y i j)) := by
    apply ZT.derive
    rw [ZT.toZ_eq prod.andE₂, ZT.toZ_add, ZT.toZ_add]
    exact congrArg (· + _) (ZT.toZ_eq rate.andE₂)
  ipra_zle zsl (h.impE right) with ZT.toZ_eq e

-- ============================================================================
-- Section 4: Local fees and targets (`TerminalLocalFees` / `TerminalNewtonSource`)
-- ============================================================================

def localNewtonExtra (q : PTm n) : PTm n := succ (denominatorOf q + zabs (numeratorOf q))

theorem localNewton_cover (q N : PTm n) : Γ ⊢[PRAAx] lt (denominatorOf q) (N + localNewtonExtra q) :=
  le_trans (Order.succ_le_succ (le_add_right _ _)) (le_add_left _ _)

def localTargets (a E : ZB) (F : PTm 1) : ZB :=
  let p := fstT (var 1)
  let x := sndT (var 1)
  let d := ZT.ofNat (scalarAt F x) * a.val p x - E.val (var 0) (var 1)
  ⟨d.pos, d.neg⟩

theorem localTarget_at (a E : ZB) (F : PTm 1) (i p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((localTargets a E F).val i (pairT p x))
      (ZT.ofNat (scalarAt F x) * a.val p x - E.val i (pairT p x)) := by
  change Γ ⊢[PRAAx] ZT.eq (ZT.subst ![i, pairT p x]
    (ZT.ofNat (scalarAt F (sndT (var 1))) * a.val (fstT (var 1)) (sndT (var 1)) - E.val (var 0) (var 1))) _
  simp only [ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat, subst_scalarAt, subst_fstT, subst_sndT,
    ZB.subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw [fst_pair p x, snd_pair p x] using
    [ZT.subst_eq, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_scalarAt]
  exact ZT.derive rfl

theorem localFee_price (a E : ZB) (F : PTm 1) (p m x : PTm n) :
    Γ ⊢[PRAAx] embeddingRows (localTargets a E F) E one m (pairT p x)
      (ZT.ofNat (scalarAt F x) * a.val p x) := by
  unfold embeddingRows
  ipra_enter [_hi, _hw] using [subst_pairT, ZT.subst_mul, ZT.subst_ofNat, subst_scalarAt, ZB.subst_val]
  ipra_scope i sh Δ shifting [p, x]
  change Δ ⊢[PRAAx] zle (ZT.ofNat (scalarAt F x') * a.val p' x')
    ((localTargets a E F).val i (pairT p' x') + E.val i (pairT p' x'))
  ipra_zle 0 with ZT.toZ_eq (localTarget_at (Γ := Δ) a E F i p' x')

def localFeeChecks (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N x : PTm n) : Fm PTm n :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    localProfileTest (localTargets a E F) (var 0) (scalarAt A z) (scalarAt m z) (scalarAt F z)
      (inst2 B (var 0) z) (inst2 Y (var 0) z) (pairT (var 0) z))

theorem localFee_charges (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N C x : PTm n)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (scalarAt A x) (scalarAt m x)))
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (determinant (scalarAt A x) (scalarAt m x))) N)
    (h : Γ ⊢[PRAAx] localFeeChecks a E A m F B Y N x) :
    Γ ⊢[PRAAx] correctedGainTests a (fees E one m) (m * F)
      (determinant (scalarAt A x) (scalarAt m x)) (scalarAt (m * F) x) (scalarAt m x) N C x := by
  unfold correctedGainTests
  ipra_enter [_hi, hp] with [hn, cover] using
    [subst_scalarAt, subst_nonzero, subst_denominatorOf, subst_determinant]
  ipra_scope p sh Δ shifting [N, x]
  ipra_split
  · refine .impI ?_
    have d := (h.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk
    have r := localProfile_corrected (localTargets a E F) E p (scalarAt A x') (scalarAt m x')
      (scalarAt F x') (inst2 B p x') (inst2 Y p x') (pairT p x') (a.val p x') hp.wk hn.wk d
      (localFee_price a E F p (scalarAt m x') x')
    rw [fees_at]
    simp only [scalarAt, PTm.subst_mul] at r ⊢
    exact r
  · exact .impI (valuation_nonneg_outside _ _ hp.wk (le_trans cover.wk Prf.hyp0))

-- ============================================================================
-- Section 5: Entrywise cell pricing (`TerminalLocalCells`)
-- ============================================================================

theorem localCell_bit (p A m : PTm n) (h : Γ ⊢[PRAAx] integralMatrix p A m) :
    Γ ⊢[PRAAx] denominatorBit p A m ≐ one := by
  apply (bounded_reflection (denominatorSyntax (var 0) (var 1) (var 2)) ![p, A, m]).iffMpr
  simpa only [denominatorSyntax, formula, integralMatrix, integralRow, integral, dvd, Fm.subst_all,
    Fm.subst_imp, subst_neg, Fm.subst_eq, subst_lt, rem, subst_ap2, PTm.subst_zero,
    subst_denominatorOf, subst_cell, Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.up_one,
    Syn.shift_var, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

def localCellPrice (a E : ZB) (F : PTm 1) (p x Y i j : PTm n) : Fm PTm n :=
  nonzero (cell Y i j) ⟶ zle (ZT.ofNat (scalarAt F x) * a.val p x)
    (value p (cell Y i j) + E.val i (pairT p x))

def localCellLine (a E : ZB) (F : PTm 1) (p m x Y i : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ localCellPrice a E F (Syn.shift p) (Syn.shift x)
    (Syn.shift Y) (Syn.shift i) (var 0))

def localCellPriced (a E : ZB) (F : PTm 1) (p m x Y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ localCellLine a E F (Syn.shift p) (Syn.shift m)
    (Syn.shift x) (Syn.shift Y) (var 0))

ipra_subst localCellPrice [subst_cell, subst_nonzero, subst_value, ZB.subst_val,
  ZT.subst_zle, subst_scalarAt]
ipra_subst localCellLine [Syn.subst_shift, Syn.shift_subst, subst_localCellPrice]
ipra_subst localCellPriced [Syn.subst_shift, Syn.shift_subst, subst_localCellLine]

theorem localCell_at_entry (a E : ZB) (F : PTm 1) (p m x Y i j : PTm n)
    (h : Γ ⊢[PRAAx] localCellPriced a E F p m x Y)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] nonzero (cell Y i j) ⟶ zle ((localTargets a E F).val i (pairT p x))
      (value p (cell Y i j)) := by
  ipra_specialize h at i as row with [hi] using [localCellPriced, subst_localCellLine]
  ipra_specialize row at j as act with [hj] using [localCellLine, subst_localCellPrice]
  ipra_enter [nz] with [act]
  have eq := localTarget_at (Γ := nonzero (cell Y i j) :: Γ) a E F i p x
  ipra_zle zsl (act.impE nz) with -ZT.toZ_eq eq

theorem localCell_integral_action (a E : ZB) (F : PTm 1) (p m x Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] localCellPriced a E F p m x Y) :
    Γ ⊢[PRAAx] denominatorBit p
      (product (diagonal (localTargets a E F) p m (pairT p x)) Y m) m ≐ one := by
  apply localCell_bit
  unfold integralMatrix integralRow
  ipra_enter [hi, hj] with [hp, h] using
    [subst_product, subst_diagonal, subst_pairT,
     _root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, subst_localCellPriced]
  ipra_scope [i, j] sh Δ shifting [p, m, x, Y]
  exact localDivision_integral_at (localTargets a E F) p' m' (pairT p' x') Y' i j hp hi hj
    (localCell_at_entry _ _ _ _ _ _ _ _ _ h hi hj)

def localCellChecks (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N x : PTm n) : Fm PTm n :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    localAction (operator (scalarAt A z) (scalarAt m z) (scalarAt F z))
      (inst2 B (var 0) z) (inst2 Y (var 0) z) (scalarAt m z) ⋏
    localCellPriced a E F (var 0) (scalarAt m z) z (inst2 Y (var 0) z))

theorem localCells_checked (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] localCellChecks a E A m F B Y N x) :
    Γ ⊢[PRAAx] localFeeChecks a E A m F B Y N x := by
  dsimp only [localFeeChecks]
  ipra_enter [hi, hp]
  have here := (h.allOpen.wk.wk.impE hi).impE hp
  exact .andI here.andE₁ (localCell_integral_action a E F _ _ _ _ hp here.andE₂)

-- ============================================================================
-- Section 6: Basis conjugation & end-to-end signedBounds (`TerminalLocalConjugation`)
-- ============================================================================

def localBasis (B m : PTm n) : Fm PTm n := rank (matrix B m m) m m ≐ m ⋏ full B m
def localConjugate (X B m : PTm n) : PTm n := solve B (product X B m) m
def localEmbedded (X B m : PTm n) : PTm n := matrixProduct (matrix X m m) (matrix B m m) m

ipra_subst localBasis
ipra_subst localConjugate
ipra_subst localEmbedded

theorem localConjugate_cell_eq (X B m i j : PTm n) (h : Γ ⊢[PRAAx] full B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (localEmbedded X B m) i j ≐
      cell (localEmbedded B (localConjugate X B m) m) i j :=
  (product_cell_embedding X B m i j hi hj).eqSymm.eqTrans (equation B _ m i j h hi hj)

private theorem agreement_bit_eq_one (A B m : PTm n)
    (h : Γ ⊢[PRAAx] formula (agreementSyntax A B m)) :
    Γ ⊢[PRAAx] agreementBit A B m ≐ one := by
  apply (bounded_reflection (agreementSyntax (var 0) (var 1) (var 2)) ![A, B, m]).iffMpr
  simpa only [agreementSyntax, formula, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
    subst_recode, subst_cell, Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.up_one,
    Syn.shift_var, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

theorem localConjugate_change_basis (X B m : PTm n) (h : Γ ⊢[PRAAx] localBasis B m) :
    Γ ⊢[PRAAx] localAction X B (localConjugate X B m) m := by
  refine .andI h.andE₁ (agreement_bit_eq_one (localEmbedded X B m)
    (localEmbedded B (localConjugate X B m) m) m ?_)
  have fullRank := h.andE₂
  simp only [agreementSyntax, formula]
  ipra_enter [hi, hj] with [fullRank] using
    [subst_recode, subst_cell, subst_localEmbedded, subst_localConjugate, subst_full]
  exact recode_congr (localConjugate_cell_eq _ _ _ _ _ fullRank hi hj)

def localConjugateProgram (A m F : PTm 1) (B : PTm 2) : PTm 2 :=
  let z := (var 1 : PTm 2)
  localConjugate (operator (scalarAt A z) (scalarAt m z) (scalarAt F z)) B (scalarAt m z)

theorem localConjugateProgram_read (A m F : PTm 1) (B : PTm 2) (p x : PTm n) :
    inst2 (localConjugateProgram A m F B) p x =
      localConjugate (operator (scalarAt A x) (scalarAt m x) (scalarAt F x))
        (inst2 B p x) (scalarAt m x) := by
  simp only [inst2, localConjugateProgram, subst_localConjugate, subst_operator, subst_scalarAt,
    Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]

def localConjugationTests (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n) : Fm PTm n :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    localBasis (inst2 B (var 0) z) (scalarAt m z) ⋏
    localCellPriced a E F (var 0) (scalarAt m z) z (inst2 (localConjugateProgram A m F B) (var 0) z))

theorem localConjugation_checked (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] localConjugationTests a E A m F B N x) :
    Γ ⊢[PRAAx] localCellChecks a E A m F B (localConjugateProgram A m F B) N x := by
  dsimp only [localCellChecks]
  ipra_enter [hi, hp]
  have row := (h.allOpen.wk.wk.impE hi).impE hp
  refine .andI ?_ row.andE₂
  rw [localConjugateProgram_read]
  exact localConjugate_change_basis _ _ _ row.andE₁

/-- End-to-end zero-`GRH` deduction of `signedBounds` on the corrected net prime
table directly from `localConjugationTests` for `q = determinant A m`. -/
theorem localConjugation_signedBounds (a E : ZB) (A m F : PTm 1) (B : PTm 2)
    (N C : PTm 1) {Δ : List (Fm PTm 1)}
    (hn : Δ ⊢[PRAAx] nonzero (determinant A m))
    (hN_le_C : Δ ⊢[PRAAx] le (N + localNewtonExtra (determinant A m)) C)
    (h : Δ ⊢[PRAAx] localConjugationTests a E A m F B
      (N + localNewtonExtra (determinant A m)) (var 0)) :
    Δ ⊢[PRAAx] signedBounds
      (LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable.table
        (LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain.net a (fees E one m) (m * F))
        (N + localNewtonExtra (determinant A m)) C (var 0))
      C (determinant A m) (m * F) m := by
  let N_tot := N + localNewtonExtra (determinant A m)
  have hcells := localConjugation_checked a E A m F B N_tot (var 0) h
  have hfees := localCells_checked a E A m F B _ N_tot (var 0) hcells
  have hchg := localFee_charges (Γ := Δ) a E A m F B (localConjugateProgram A m F B) N_tot C (var 0)
  simp only [at_variable] at hchg
  have htests := hchg hn (localNewton_cover _ N) hfees
  exact correctedGain_signedBounds a (fees E one m) (m * F) (determinant A m) (m * F) m N_tot C (var 0)
    hN_le_C htests

#print axioms localAction_determinant_eq
#print axioms localLattice_sound
#print axioms localLattice_bound
#print axioms localLattice_signed
#print axioms total_one_eq_sum
#print axioms localProfile_original
#print axioms localProfile_sound
#print axioms localProfile_corrected
#print axioms localDivision_entry
#print axioms localDivision_integral_at
#print axioms localNewton_cover
#print axioms localTarget_at
#print axioms localFee_price
#print axioms localFee_charges
#print axioms localCell_bit
#print axioms localCell_at_entry
#print axioms localCell_integral_action
#print axioms localCells_checked
#print axioms localConjugate_cell_eq
#print axioms localConjugate_change_basis
#print axioms localConjugateProgram_read
#print axioms localConjugation_checked
#print axioms localConjugation_signedBounds

end LeanProofs.IPRA.Analysis.LocalLatticeConjugationAndCells
