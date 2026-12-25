import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTowerField
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicActionTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicExtension
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilteredHilbert90
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterRegular
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticCyclicExtensionBridge

/-! # Separability filters for involutive extensions and unramified biquadratic genus orders

Constructs explicit 4-term integral `Separates` filters for period-2
automorphisms of commutative rational algebras and transports them to
computed maximal overorders `p.enlarged` via `embedOver`:

1. **Section 1 (Explicit positive Bézout coefficients)**:
   - `bezoutPosLeft`, `bezoutPosRight`, and `bezout_pos_eq`: for coprime
     `q₁, q₂ ≥ 1`, produces nonnegative `u, v` with `u * q₁ = v * q₂ + 1`.
2. **Section 2 (4-column packing)**:
   - `cols2`, `cols4`, `integer_cols2`, `integer_cols4`, and
     `colOfMat_cols4_{0,1,2,3}`.
3. **Section 3 (General 4-term degree-2 `Separates` and transport)**:
   - `skewFilterLeft`, `skewFilterRight`,
     `involutive_separates_of_skew_combination`: given any integral
     `α₁, α₂, γ₁, γ₂` with `γ₁(α₁ - Sα₁) + γ₂(α₂ - Sα₂) = e`, builds an
     explicit 4-term `Separates` witness for `(E, S, d, two)`.
   - `embedOver_neg`, `embedOver_sub`, `embedOver_transportMatrix`,
     `enlarged_separates_of_skew_combination`,
     `enlarged_hilbert90_of_skew_combination`: transports any such witness
     directly to `p.enlarged` for an opaque `p : OrderProgram`.
   - `enlarged_separates_of_neg_squares_bezout`: specializes to two
     skew elements with `δ₁² + q₁ e = 0`, `δ₂² + q₂ e = 0`, and
     `gcd q₁ q₂ = 1`.
4. **Section 4 (Concrete unramified biquadratic genus order `ℤ[i] ⊗ 𝒪_{-d}`)**:
   - `biquadraticGenusTraceOrder`, `biquadraticGenusOrderProgram`,
     `biquadraticGenus_orderData`, and `biquadraticGenus_enlarged_separates`:
     for `prime d` and `d + 1 = 4c`, proves `orderData` and constructs an
     explicit 4-term `Separates` filter on the computed maximal overorder
     of `ℤ[i] ⊗ 𝒪_{-d}` for the involution fixing `ℚ(√(+d))`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_congr negative_congr)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalBlockMatrices (hcatMat hcatMat_left hcatMat_right)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_assoc matAdd_congr_matEq matAdd_neg_cancel matAdd_zero_left
   matAdd_zero_right matNeg matNeg_congr_matEq zeroMat)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm imaginary)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (power power_succ power_zero)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct
  (annihilates filtered filtered_congr filtered_succ filtered_zero respects respects_matrix
   sandwich twistedWitness)
open LeanProofs.IPRA.Analysis.RationalDivision
  (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
   rationalEq_add_zero_left rationalEq_multiply_one_right rationalEq_multiply_zero_right
   rationalEq_negative_congr rationalEq_subtract_congr subtract_zero_right rationalEq_recode)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect subst_integerRect integer_add integer_hcat integer_mul integer_neg integer_zero)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron matKron_congr_matEq matMul_matKron)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (cell_congr condVal condVal_one condVal_zero identityMat isEq isEq_of_eq isEq_of_ne
   matEq matEq_matMul matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left matMul_id_right)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right matNeg_neg scaleMat_neg)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_right matSub matSub_at matSub_congr_matEq matSub_self scaleMat_sub)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr nat_scale_mul)
open LeanProofs.IPRA.Analysis.RationalMetricGraph
  (TraceOrder simpleTensor simple_vector tensor_action tensor_height_one tensor_vectors integer_tensor)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul colOfMat colOfMat_at isCommRatAlg isRatAlg isRatAlg_leftUnit
   matMul_stdCol regRep regRep_add regRep_algMul regRep_congr_matEq
   regRep_neg regRep_scale regRep_stdCol regRep_sub stdCol stdCol_diag stdCol_off)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo (at00 at01 at10 at11)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Explicit positive Bézout coefficients
-- ============================================================================

section PositiveBezout

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Nonnegative left Bézout coefficient `u` with `u * q₁ = v * q₂ + 1` when `gcd q₁ q₂ = 1`. -/
def bezoutPosLeft (q₁ q₂ : PTm n) : PTm n :=
  let u₀ := Bezout.cur one zero (succ q₂) q₁ q₂
  let v₀ := Bezout.cur zero one (succ q₂) q₁ q₂
  let K := u₀ + v₀ + one
  condVal (isEq (one + v₀ * q₂) (u₀ * q₁)) u₀ (monus (q₂ * K) u₀)

/-- Nonnegative right Bézout coefficient `v` with `u * q₁ = v * q₂ + 1` when `gcd q₁ q₂ = 1`. -/
def bezoutPosRight (q₁ q₂ : PTm n) : PTm n :=
  let u₀ := Bezout.cur one zero (succ q₂) q₁ q₂
  let v₀ := Bezout.cur zero one (succ q₂) q₁ q₂
  let K := u₀ + v₀ + one
  condVal (isEq (one + v₀ * q₂) (u₀ * q₁)) v₀ (monus (q₁ * K) v₀)

/-- Explicit positive Bézout identity `bezoutPosLeft q₁ q₂ * q₁ = bezoutPosRight q₁ q₂ * q₂ + 1`. -/
theorem bezout_pos_eq {q₁ q₂ : PTm n}
    (hg : Γ ⊢[PRAAx] gcd q₁ q₂ ≐ one)
    (hq₁ : Γ ⊢[PRAAx] le one q₁)
    (hq₂ : Γ ⊢[PRAAx] le one q₂) :
    Γ ⊢[PRAAx] bezoutPosLeft q₁ q₂ * q₁ ≐ bezoutPosRight q₁ q₂ * q₂ + one := by
  unfold bezoutPosLeft bezoutPosRight
  let u₀ := Bezout.cur one zero (succ q₂) q₁ q₂
  let v₀ := Bezout.cur zero one (succ q₂) q₁ q₂
  let K := u₀ + v₀ + one
  have hbez := bezout_at (Γ := Γ) q₁ q₂
  refine .orE hbez ?_ ?_
  · have hpos : ((gcd q₁ q₂ + v₀ * q₂ ≐ u₀ * q₁) :: Γ) ⊢[PRAAx] one + v₀ * q₂ ≐ u₀ * q₁ :=
      (congrAdd hg.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0
    have hcond := isEq_of_eq hpos
    exact (congrMul (condVal_one (tVal := u₀) (fVal := monus (q₂ * K) u₀) hcond) (.eqRefl q₁)).eqTrans
      (hpos.eqSymm.eqTrans ((add_comm one (v₀ * q₂)).eqTrans
        (congrAdd (congrMul (condVal_one (tVal := v₀) (fVal := monus (q₁ * K) v₀) hcond).eqSymm (.eqRefl q₂)) (.eqRefl one))))
  · have hneg_eq : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx] one + u₀ * q₁ ≐ v₀ * q₂ :=
      (congrAdd hg.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0
    have hne : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx] neg (one + v₀ * q₂ ≐ u₀ * q₁) := by
      refine .impI ?_
      have hbad : ((one + v₀ * q₂ ≐ u₀ * q₁) :: (gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx]
          (u₀ * q₁ + v₀ * q₂) + two ≐ u₀ * q₁ + v₀ * q₂ := by
        ipra_lc natEq Prf.hyp0 + natEq hneg_eq.wk
      have hge : ((one + v₀ * q₂ ≐ u₀ * q₁) :: (gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx]
          lt (u₀ * q₁ + v₀ * q₂) (u₀ * q₁ + v₀ * q₂) :=
        le_of_eq_add (d := one) (hbad.eqSymm.eqTrans (by ipra_ring))
      exact lt_irrefl _ Fm.bot hge
    have hcond := isEq_of_ne hne
    have h1 : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx] le u₀ (q₂ * K) := by
      have hK : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx] le K (q₂ * K) :=
        le_congr (one_mul K) (.eqRefl _) (mul_le_mul_right K hq₂.wk)
      have huK : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx] le u₀ K :=
        le_of_eq_add (d := v₀ + one) (add_assoc u₀ v₀ one)
      exact le_trans huK hK
    have h2 : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx] le v₀ (q₁ * K) := by
      have hK : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx] le K (q₁ * K) :=
        le_congr (one_mul K) (.eqRefl _) (mul_le_mul_right K hq₁.wk)
      have hvK : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx] le v₀ K :=
        le_of_eq_add (d := u₀ + one) ((congrAdd (add_comm u₀ v₀) (.eqRefl one)).eqTrans (add_assoc v₀ u₀ one))
      exact le_trans hvK hK
    have hm1 := eq_add_of_le h1
    have hm2 := eq_add_of_le h2
    have hgoal : ((gcd q₁ q₂ + u₀ * q₁ ≐ v₀ * q₂) :: Γ) ⊢[PRAAx]
        monus (q₂ * K) u₀ * q₁ ≐ monus (q₁ * K) v₀ * q₂ + one := by
      ipra_lc -𝔞 q₁ * natEq hm1 + 𝔞 q₂ * natEq hm2 - natEq hneg_eq
    exact (congrMul (condVal_zero (tVal := u₀) (fVal := monus (q₂ * K) u₀) hcond) (.eqRefl q₁)).eqTrans
      (hgoal.eqTrans (congrAdd (congrMul (condVal_zero (tVal := v₀) (fVal := monus (q₁ * K) v₀) hcond).eqSymm (.eqRefl q₂)) (.eqRefl one)))

end PositiveBezout

-- ============================================================================
-- Section 2: 4-column packing helpers
-- ============================================================================

section ColPacking

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Horizontal concatenation of two `d × 1` columns into a `d × 2` matrix. -/
def cols2 (d C₀ C₁ : PTm n) : PTm n := hcatMat C₀ C₁ d one one

/-- Horizontal concatenation of four `d × 1` columns into a `d × 4` matrix. -/
def cols4 (d C₀ C₁ C₂ C₃ : PTm n) : PTm n :=
  hcatMat (cols2 d C₀ C₁) (cols2 d C₂ C₃) d two two

private theorem subst_cols2 {m : ℕ} (σ : Fin n → PTm m) (d C₀ C₁ : PTm n) :
    Syn.subst σ (cols2 d C₀ C₁) =
      cols2 (Syn.subst σ d) (Syn.subst σ C₀) (Syn.subst σ C₁) := by
  simp only [cols2, RationalBlockMatrices.subst_hcatMat, InductTactics.subst_one]

private theorem subst_cols4 {m : ℕ} (σ : Fin n → PTm m) (d C₀ C₁ C₂ C₃ : PTm n) :
    Syn.subst σ (cols4 d C₀ C₁ C₂ C₃) =
      cols4 (Syn.subst σ d) (Syn.subst σ C₀) (Syn.subst σ C₁)
        (Syn.subst σ C₂) (Syn.subst σ C₃) := by
  simp only [cols4, RationalBlockMatrices.subst_hcatMat, subst_cols2, InductTactics.subst_two]

private theorem one_add_one_eq_two : Γ ⊢[PRAAx] (one : PTm n) + one ≐ two := by ipra_ring
private theorem two_add_two_eq_four : Γ ⊢[PRAAx] (two : PTm n) + two ≐ succ (succ two) := by ipra_ring

theorem integer_cols2 {d C₀ C₁ : PTm n}
    (h₀ : Γ ⊢[PRAAx] integerRect C₀ d one) (h₁ : Γ ⊢[PRAAx] integerRect C₁ d one) :
    Γ ⊢[PRAAx] integerRect (cols2 d C₀ C₁) d two := by
  have h := integer_hcat h₀ h₁
  ipra_rw [one_add_one_eq_two] at h using [subst_integerRect]
  exact h

theorem integer_cols4 {d C₀ C₁ C₂ C₃ : PTm n}
    (h₀ : Γ ⊢[PRAAx] integerRect C₀ d one) (h₁ : Γ ⊢[PRAAx] integerRect C₁ d one)
    (h₂ : Γ ⊢[PRAAx] integerRect C₂ d one) (h₃ : Γ ⊢[PRAAx] integerRect C₃ d one) :
    Γ ⊢[PRAAx] integerRect (cols4 d C₀ C₁ C₂ C₃) d (succ (succ two)) := by
  have h := integer_hcat (integer_cols2 h₀ h₁) (integer_cols2 h₂ h₃)
  ipra_rw [two_add_two_eq_four] at h using [subst_integerRect]
  exact h

private theorem monus_succ_self_eq_one (a : PTm n) : Γ ⊢[PRAAx] monus (succ a) a ≐ one := by
  have h : Γ ⊢[PRAAx] succ a ≐ a + monus (succ a) a := eq_add_of_le (le_succ_self a)
  ipra_lc -natEq h

theorem colOfMat_cols4_0 (d C₀ C₁ C₂ C₃ : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat (cols4 d C₀ C₁ C₂ C₃) zero d) C₀ d one := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [RationalStarAlgebraTraceForm.subst_colOfMat,
    RationalMatrixAlgebra.subst_matEq, InductTactics.subst_one, subst_cols4]
  ipra_scope [i, j] _ _ shifting [d, C₀, C₁, C₂, C₃]
  have hj0 := Order.eq_zero_of_lt_one hj
  have e := (colOfMat_at (cols4 d' C₀' C₁' C₂' C₃') zero d' i hi).eqTrans
    ((hcatMat_left (cols2 d' C₀' C₁') (cols2 d' C₂' C₃') d' two two i zero hi (by ipra_le!)).eqTrans
      (hcatMat_left C₀' C₁' d' one one i zero hi (le_refl one)))
  exact rationalEq_of_eq ((cell_congr (.eqRefl _) (.eqRefl i) hj0).eqTrans
    (e.eqTrans (cell_congr (.eqRefl _) (.eqRefl i) hj0.eqSymm)))

theorem colOfMat_cols4_1 (d C₀ C₁ C₂ C₃ : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat (cols4 d C₀ C₁ C₂ C₃) one d) C₁ d one := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [RationalStarAlgebraTraceForm.subst_colOfMat,
    RationalMatrixAlgebra.subst_matEq, InductTactics.subst_one, subst_cols4]
  ipra_scope [i, j] _ _ shifting [d, C₀, C₁, C₂, C₃]
  have hj0 := Order.eq_zero_of_lt_one hj
  have e := (colOfMat_at (cols4 d' C₀' C₁' C₂' C₃') one d' i hi).eqTrans
    ((hcatMat_left (cols2 d' C₀' C₁') (cols2 d' C₂' C₃') d' two two i one hi (le_refl two)).eqTrans
      ((hcatMat_right C₀' C₁' d' one one i one hi (le_refl one) (by ipra_le!)).eqTrans
        (cell_congr (.eqRefl C₁') (.eqRefl i) (monus_self one))))
  exact rationalEq_of_eq ((cell_congr (.eqRefl _) (.eqRefl i) hj0).eqTrans
    (e.eqTrans (cell_congr (.eqRefl _) (.eqRefl i) hj0.eqSymm)))

theorem colOfMat_cols4_2 (d C₀ C₁ C₂ C₃ : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat (cols4 d C₀ C₁ C₂ C₃) two d) C₂ d one := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [RationalStarAlgebraTraceForm.subst_colOfMat,
    RationalMatrixAlgebra.subst_matEq, InductTactics.subst_one, subst_cols4]
  ipra_scope [i, j] _ _ shifting [d, C₀, C₁, C₂, C₃]
  have hj0 := Order.eq_zero_of_lt_one hj
  have e := (colOfMat_at (cols4 d' C₀' C₁' C₂' C₃') two d' i hi).eqTrans
    ((hcatMat_right (cols2 d' C₀' C₁') (cols2 d' C₂' C₃') d' two two i two hi (le_refl two) (by ipra_le!)).eqTrans
      ((cell_congr (.eqRefl (cols2 d' C₂' C₃')) (.eqRefl i) (monus_self two)).eqTrans
        (hcatMat_left C₂' C₃' d' one one i zero hi (le_refl one))))
  exact rationalEq_of_eq ((cell_congr (.eqRefl _) (.eqRefl i) hj0).eqTrans
    (e.eqTrans (cell_congr (.eqRefl _) (.eqRefl i) hj0.eqSymm)))

theorem colOfMat_cols4_3 (d C₀ C₁ C₂ C₃ : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat (cols4 d C₀ C₁ C₂ C₃) (succ two) d) C₃ d one := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [RationalStarAlgebraTraceForm.subst_colOfMat,
    RationalMatrixAlgebra.subst_matEq, InductTactics.subst_one, subst_cols4]
  ipra_scope [i, j] _ _ shifting [d, C₀, C₁, C₂, C₃]
  have hj0 := Order.eq_zero_of_lt_one hj
  have e := (colOfMat_at (cols4 d' C₀' C₁' C₂' C₃') (succ two) d' i hi).eqTrans
    ((hcatMat_right (cols2 d' C₀' C₁') (cols2 d' C₂' C₃') d' two two i (succ two) hi (by ipra_le!) (by ipra_le!)).eqTrans
      ((cell_congr (.eqRefl (cols2 d' C₂' C₃')) (.eqRefl i) (monus_succ_self_eq_one two)).eqTrans
        ((hcatMat_right C₂' C₃' d' one one i one hi (le_refl one) (by ipra_le!)).eqTrans
          (cell_congr (.eqRefl C₃') (.eqRefl i) (monus_self one)))))
  exact rationalEq_of_eq ((cell_congr (.eqRefl _) (.eqRefl i) hj0).eqTrans
    (e.eqTrans (cell_congr (.eqRefl _) (.eqRefl i) hj0.eqSymm)))

end ColPacking

-- ============================================================================
-- Section 3: General 4-term degree-2 `Separates` and transport to `p.enlarged`
-- ============================================================================

section SkewFilter

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Left `d × 4` coefficient matrix of the 4-term skew separability filter. -/
def skewFilterLeft (E S d α₁ α₂ γ₁ γ₂ : PTm n) : PTm n :=
  cols4 d γ₁ (matNeg (algMul E d γ₁ (matMul S α₁ d d one)) d one)
    γ₂ (matNeg (algMul E d γ₂ (matMul S α₂ d d one)) d one)

/-- Right `d × 4` coefficient matrix of the 4-term skew separability filter. -/
def skewFilterRight (d e α₁ α₂ : PTm n) : PTm n :=
  cols4 d α₁ e α₂ e

private theorem filtered_four_eq (E d A B P : PTm n) :
    Γ ⊢[PRAAx] matEq (filtered E d A B P (succ (succ two)))
      (matAdd (matAdd (sandwich E d A B P zero) (sandwich E d A B P one) d d)
        (matAdd (sandwich E d A B P two) (sandwich E d A B P (succ two)) d d) d d) d d := by
  have h1 : Γ ⊢[PRAAx] filtered E d A B P (succ (succ two)) ≐
      matAdd (matAdd (matAdd (matAdd (zeroMat d d) (sandwich E d A B P zero) d d)
        (sandwich E d A B P one) d d) (sandwich E d A B P two) d d)
        (sandwich E d A B P (succ two)) d d := by
    change Γ ⊢[PRAAx] filtered E d A B P (succ (succ (succ (succ zero)))) ≐ _
    ipra_rw [filtered_succ, filtered_succ, filtered_succ, filtered_succ, filtered_zero]
  exact ipra_chain matEq_trans [
    matEq_of_eq h1,
    matAdd_congr_matEq (matAdd_congr_matEq (matAdd_congr_matEq
      (matAdd_zero_left _ d d) (matEq_refl _ d d)) (matEq_refl _ d d)) (matEq_refl _ d d),
    matAdd_assoc _ _ _ d d]

private theorem sandwich_congr_cols {E d A B P j X Y : PTm n}
    (hX : Γ ⊢[PRAAx] matEq (colOfMat A j d) X d one)
    (hY : Γ ⊢[PRAAx] matEq (colOfMat B j d) Y d one) :
    Γ ⊢[PRAAx] matEq (sandwich E d A B P j)
      (matMul (regRep E d X) (matMul P (regRep E d Y) d d d) d d d) d d :=
  matEq_matMul (regRep_congr_matEq hX) (matMul_congr_right P d d d (regRep_congr_matEq hY))

private theorem skew_pair_unit {E e d α γ Sα : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg E e d) :
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul (regRep E d γ) (matMul (identityMat d) (regRep E d α) d d d) d d d)
        (matMul (regRep E d (matNeg (algMul E d γ Sα) d one))
          (matMul (identityMat d) (regRep E d e) d d d) d d d) d d)
      (regRep E d (algMul E d γ (matSub α Sα d one))) d d := by
  have ht0 := ipra_chain matEq_trans [
    matMul_congr_right (regRep E d γ) d d d (matMul_id_left (regRep E d α) d d),
    matEq_symm (regRep_algMul E e d γ α hAlg)]
  have ht1 := ipra_chain matEq_trans [
    matMul_congr_right _ d d d (matMul_id_left (regRep E d e) d d),
    matMul_congr_right _ d d d (isRatAlg_leftUnit hAlg),
    matMul_id_right _ d d,
    regRep_neg E d (algMul E d γ Sα)]
  exact ipra_chain matEq_trans [
    matAdd_congr_matEq ht0 ht1,
    matEq_symm (regRep_sub E d (algMul E d γ α) (algMul E d γ Sα)),
    regRep_congr_matEq (matEq_symm (matMul_sub_right (regRep E d γ) α Sα d d one))]

private theorem skew_pair_action {E e d S α γ : PTm n}
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul (regRep E d γ) (matMul S (regRep E d α) d d d) d d d)
        (matMul (regRep E d (matNeg (algMul E d γ (matMul S α d d one)) d one))
          (matMul S (regRep E d e) d d d) d d d) d d)
      (zeroMat d d) d d := by
  let Sα := matMul S α d d one
  have hAlg := comm.andE₁
  have ht0 := ipra_chain matEq_trans [
    matMul_congr_right (regRep E d γ) d d d (matEq_symm (respects_matrix comm act α)),
    matEq_symm (matMul_assoc (regRep E d γ) (regRep E d Sα) S d d d d),
    matMul_congr_left S d d d (matEq_symm (regRep_algMul E e d γ Sα hAlg))]
  have ht1 := ipra_chain matEq_trans [
    matMul_congr_right _ d d d (matMul_congr_right S d d d (isRatAlg_leftUnit hAlg)),
    matMul_congr_right _ d d d (matMul_id_right S d d),
    matMul_congr_left S d d d (regRep_neg E d (algMul E d γ Sα)),
    matMul_neg_left (regRep E d (algMul E d γ Sα)) S d d d]
  exact ipra_chain matEq_trans [
    matAdd_congr_matEq ht0 ht1,
    matAdd_neg_cancel _ d d]

/-- On any commutative rational algebra with a multiplicative action `S`, any
skew combination `γ₁(α₁ - Sα₁) + γ₂(α₂ - Sα₂) = e` produces a 4-term filter
fixing `I` and annihilating `S`. -/
theorem skewFilter_unit_prf {E e d S α₁ α₂ γ₁ γ₂ : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg E e d)
    (hcomb : Γ ⊢[PRAAx] matEq
      (matAdd (algMul E d γ₁ (matSub α₁ (matMul S α₁ d d one) d one))
        (algMul E d γ₂ (matSub α₂ (matMul S α₂ d d one) d one)) d one) e d one) :
    Γ ⊢[PRAAx] matEq
      (filtered E d (skewFilterLeft E S d α₁ α₂ γ₁ γ₂) (skewFilterRight d e α₁ α₂)
        (identityMat d) (succ (succ two)))
      (identityMat d) d d := by
  let A₀ := γ₁
  let A₁ := matNeg (algMul E d γ₁ (matMul S α₁ d d one)) d one
  let A₂ := γ₂
  let A₃ := matNeg (algMul E d γ₂ (matMul S α₂ d d one)) d one
  let A := skewFilterLeft E S d α₁ α₂ γ₁ γ₂
  let B := skewFilterRight d e α₁ α₂
  have h01 := ipra_chain matEq_trans [
    matAdd_congr_matEq
      (sandwich_congr_cols (E := E) (P := identityMat d)
        (colOfMat_cols4_0 d A₀ A₁ A₂ A₃) (colOfMat_cols4_0 d α₁ e α₂ e))
      (sandwich_congr_cols (E := E) (P := identityMat d)
        (colOfMat_cols4_1 d A₀ A₁ A₂ A₃) (colOfMat_cols4_1 d α₁ e α₂ e)),
    skew_pair_unit (α := α₁) (γ := γ₁) (Sα := matMul S α₁ d d one) hAlg]
  have h23 := ipra_chain matEq_trans [
    matAdd_congr_matEq
      (sandwich_congr_cols (E := E) (P := identityMat d)
        (colOfMat_cols4_2 d A₀ A₁ A₂ A₃) (colOfMat_cols4_2 d α₁ e α₂ e))
      (sandwich_congr_cols (E := E) (P := identityMat d)
        (colOfMat_cols4_3 d A₀ A₁ A₂ A₃) (colOfMat_cols4_3 d α₁ e α₂ e)),
    skew_pair_unit (α := α₂) (γ := γ₂) (Sα := matMul S α₂ d d one) hAlg]
  exact ipra_chain matEq_trans [
    filtered_four_eq E d A B (identityMat d),
    matAdd_congr_matEq h01 h23,
    matEq_symm (regRep_add E d _ _),
    regRep_congr_matEq hcomb,
    isRatAlg_leftUnit hAlg]

/-- The 4-term skew filter annihilates `power S d i` for every `0 < i < two`. -/
theorem skewFilter_annihilates_prf {E e d S α₁ α₂ γ₁ γ₂ : PTm n}
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] annihilates E d
      (skewFilterLeft E S d α₁ α₂ γ₁ γ₂) (skewFilterRight d e α₁ α₂) S
      (succ (succ two)) two := by
  let A₀ := γ₁
  let A₁ := matNeg (algMul E d γ₁ (matMul S α₁ d d one)) d one
  let A₂ := γ₂
  let A₃ := matNeg (algMul E d γ₂ (matMul S α₂ d d one)) d one
  let A := skewFilterLeft E S d α₁ α₂ γ₁ γ₂
  let B := skewFilterRight d e α₁ α₂
  have hS_zero : Γ ⊢[PRAAx] matEq (filtered E d A B S (succ (succ two))) (zeroMat d d) d d := by
    have h01 := ipra_chain matEq_trans [
      matAdd_congr_matEq
        (sandwich_congr_cols (E := E) (P := S)
          (colOfMat_cols4_0 d A₀ A₁ A₂ A₃) (colOfMat_cols4_0 d α₁ e α₂ e))
        (sandwich_congr_cols (E := E) (P := S)
          (colOfMat_cols4_1 d A₀ A₁ A₂ A₃) (colOfMat_cols4_1 d α₁ e α₂ e)),
      skew_pair_action (α := α₁) (γ := γ₁) comm act]
    have h23 := ipra_chain matEq_trans [
      matAdd_congr_matEq
        (sandwich_congr_cols (E := E) (P := S)
          (colOfMat_cols4_2 d A₀ A₁ A₂ A₃) (colOfMat_cols4_2 d α₁ e α₂ e))
        (sandwich_congr_cols (E := E) (P := S)
          (colOfMat_cols4_3 d A₀ A₁ A₂ A₃) (colOfMat_cols4_3 d α₁ e α₂ e)),
      skew_pair_action (α := α₂) (γ := γ₂) comm act]
    exact ipra_chain matEq_trans [
      filtered_four_eq E d A B S,
      matAdd_congr_matEq h01 h23,
      matAdd_zero_left (zeroMat d d) d d]
  have hpow1 : Γ ⊢[PRAAx] matEq (power S d one) S d d :=
    matEq_trans (matEq_of_eq (by
      change Γ ⊢[PRAAx] power S d (succ zero) ≐ matMul S (identityMat d) d d d
      ipra_rw [power_succ, power_zero])) (matMul_id_right S d d)
  unfold annihilates
  ipra_enter [hi, hpos] with [hS_zero, hpow1] using [
    RationalMatrixAlgebra.subst_matEq, RationalCyclicProduct.subst_filtered,
    RationalCyclicAction.subst_power, RationalBlockTriangular.subst_zeroMat]
  ipra_scope i _ _ shifting [E, d, A, B, S]
  have hi1 := le_antisymm hpos (Order.le_of_lt_succ hi)
  have hpeq : (le one (var 0) :: lt (var 0) two :: List.map Fm.shift Γ) ⊢[PRAAx]
      matEq (power S' d' i) S' d' d' := by
    ipra_rw [hi1.eqSymm] using [RationalMatrixAlgebra.subst_matEq, RationalCyclicAction.subst_power]
    exact hpow1
  exact matEq_trans (filtered_congr E' A' B' (succ (succ two)) hpeq) hS_zero

/-- Model-level degree-2 `Separates` witness from an integral skew combination. -/
theorem involutive_separates_of_skew_combination {M : PRAModel} {x : M.V}
    {E e d D S α₁ α₂ γ₁ γ₂ : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (iS : integerRect S d d ∈ theory M x)
    (act : respects E S d ∈ theory M x)
    (iα₁ : integerRect α₁ d one ∈ theory M x)
    (iα₂ : integerRect α₂ d one ∈ theory M x)
    (iγ₁ : integerRect γ₁ d one ∈ theory M x)
    (iγ₂ : integerRect γ₂ d one ∈ theory M x)
    (hcomb : matEq
      (matAdd (algMul E d γ₁ (matSub α₁ (matMul S α₁ d d one) d one))
        (algMul E d γ₂ (matSub α₂ (matMul S α₂ d d one) d one)) d one) e d one ∈ theory M x) :
    Separates M x E S d two
      (skewFilterLeft E S d α₁ α₂ γ₁ γ₂)
      (skewFilterRight d e α₁ α₂)
      (succ (succ two)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ipra_derive [ord, iS, iα₁, iα₂, iγ₁, iγ₂]
    have h1 := integer_neg (integer_product ord.andE₂.andE₁ iγ₁ (integer_mul iS iα₁))
    have h2 := integer_neg (integer_product ord.andE₂.andE₁ iγ₂ (integer_mul iS iα₂))
    exact integer_cols4 iγ₁ h1 iγ₂ h2
  · ipra_derive [ord, iα₁, iα₂]
    exact integer_cols4 iα₁ ord.andE₂.andE₂.andE₁ iα₂ ord.andE₂.andE₂.andE₁
  · ipra_derive [ord, hcomb]
    exact skewFilter_unit_prf ord.andE₁.andE₁.andE₁ hcomb
  · ipra_derive [ord, act]
    exact skewFilter_annihilates_prf ord.andE₁.andE₁ act

private theorem basis_full_isf {p : OrderProgram} {Δ : List (Fm PTm 1)}
    (ord : Δ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Δ ⊢[PRAAx] integerRect p.basis p.d p.d ⋏ le one (weight p.basis p.d) := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hc, _⟩
  exact stage_full ord a hc (le_refl p.d)

/-- `embedOver` preserves negation of integral columns. -/
theorem embedOver_neg {Δ : List (Fm PTm 1)} {p : OrderProgram} {X : PTm 1}
    (ord : Δ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (iX : Δ ⊢[PRAAx] integerRect X p.d one) :
    Δ ⊢[PRAAx] matEq (embedOver p (matNeg X p.d one))
      (matNeg (embedOver p X) p.d one) p.d one := by
  have f := basis_full_isf ord
  have s1 := embedOver_spec ord (integer_neg iX)
  have s2 := embedOver_spec ord iX
  exact cancel_left f.andE₂ (ipra_chain matEq_trans [
    s1.andE₂,
    scaleMat_neg (natCode p.denom) X p.d one,
    matNeg_congr_matEq (matEq_symm s2.andE₂),
    matEq_symm (matMul_neg_right p.basis (embedOver p X) p.d p.d one)])

/-- `embedOver` preserves subtraction of integral columns. -/
theorem embedOver_sub {Δ : List (Fm PTm 1)} {p : OrderProgram} {X Y : PTm 1}
    (ord : Δ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (iX : Δ ⊢[PRAAx] integerRect X p.d one)
    (iY : Δ ⊢[PRAAx] integerRect Y p.d one) :
    Δ ⊢[PRAAx] matEq (embedOver p (matSub X Y p.d one))
      (matSub (embedOver p X) (embedOver p Y) p.d one) p.d one := by
  have h1 := embedOver_add ord iX (integer_neg iY)
  have h2 := matAdd_congr_matEq (matEq_refl (embedOver p X) p.d one) (embedOver_neg ord iY)
  exact matEq_trans h1 h2

/-- `embedOver` intertwines an original action `S` with `transportMatrix p p S`. -/
theorem embedOver_transportMatrix {M : PRAModel} {x : M.V} {p : OrderProgram} {S X : PTm 1}
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iX : integerRect X p.d one ∈ theory M x) :
    matEq (matMul (transportMatrix p p S) (embedOver p X) p.d p.d one)
      (embedOver p (matMul S X p.d p.d one)) p.d one ∈ theory M x := by
  have hcomm := t.commute (action_of_respects (p := p) t.source act)
  ipra_derive [ord := t.source, iS := t.integral, iX, hcomm]
  have f := basis_full_isf ord
  have sX := embedOver_spec ord iX
  have sSX := embedOver_spec ord (integer_mul iS iX)
  exact cancel_left f.andE₂ (ipra_chain matEq_trans [
    matEq_symm (matMul_assoc p.basis (transportMatrix p p S) (embedOver p X) p.d p.d p.d one),
    matMul_congr_left (embedOver p X) p.d p.d one hcomm,
    matMul_assoc S p.basis (embedOver p X) p.d p.d p.d one,
    matMul_congr_right S p.d p.d one sX.andE₂,
    scaleMat_mul_left (natCode p.denom) S X p.d p.d one,
    matEq_symm sSX.andE₂])

/-- Transport any integral 4-term skew combination from an opaque `OrderProgram` `p`
to a degree-2 `Separates` filter on `p.enlarged` for `transportMatrix p p S`. -/
theorem enlarged_separates_of_skew_combination {M : PRAModel} {x : M.V}
    {p : OrderProgram} {S α₁ α₂ γ₁ γ₂ : PTm 1}
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iα₁ : integerRect α₁ p.d one ∈ theory M x)
    (iα₂ : integerRect α₂ p.d one ∈ theory M x)
    (iγ₁ : integerRect γ₁ p.d one ∈ theory M x)
    (iγ₂ : integerRect γ₂ p.d one ∈ theory M x)
    (hcomb : matEq
      (matAdd (algMul p.E p.d γ₁ (matSub α₁ (matMul S α₁ p.d p.d one) p.d one))
        (algMul p.E p.d γ₂ (matSub α₂ (matMul S α₂ p.d p.d one) p.d one)) p.d one)
      p.e p.d one ∈ theory M x) :
    let V := transportMatrix p p S
    Separates M x p.enlarged.E V p.d two
      (skewFilterLeft p.enlarged.E V p.d (embedOver p α₁) (embedOver p α₂)
        (embedOver p γ₁) (embedOver p γ₂))
      (skewFilterRight p.d p.enlarged.e (embedOver p α₁) (embedOver p α₂))
      (succ (succ two)) := by
  intro V
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
    ipra_fact [ord := t.source] => OrderProgram.enlarged_data (p := p) ord
  have iV : integerRect V p.d p.d ∈ theory M x :=
    (t.matrix (action_of_respects (p := p) t.source act)).1
  have actE : respects p.enlarged.E V p.d ∈ theory M x :=
    t.respects_matrix act
  have eiα₁ : integerRect (embedOver p α₁) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iα₁] => (embedOver_spec ord iα₁).andE₁
  have eiα₂ : integerRect (embedOver p α₂) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iα₂] => (embedOver_spec ord iα₂).andE₁
  have eiγ₁ : integerRect (embedOver p γ₁) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iγ₁] => (embedOver_spec ord iγ₁).andE₁
  have eiγ₂ : integerRect (embedOver p γ₂) p.d one ∈ theory M x :=
    ipra_fact [ord := t.source, iγ₂] => (embedOver_spec ord iγ₂).andE₁
  have hterm (α γ : PTm 1)
      (iα : integerRect α p.d one ∈ theory M x)
      (iγ : integerRect γ p.d one ∈ theory M x) :
      matEq (algMul p.enlarged.E p.d (embedOver p γ)
          (matSub (embedOver p α) (matMul V (embedOver p α) p.d p.d one) p.d one))
        (embedOver p (algMul p.E p.d γ (matSub α (matMul S α p.d p.d one) p.d one)))
        p.d one ∈ theory M x := by
    have hVα := embedOver_transportMatrix t act iα
    ipra_derive [ord := t.source, iS := t.integral, iα, iγ, hVα]
    have iSα := integer_mul iS iα
    have iδ := integer_add iα (integer_neg iSα)
    have hsub := matEq_trans
      (matSub_congr_matEq (matEq_refl (embedOver p α) p.d one) hVα)
      (matEq_symm (embedOver_sub ord iα iSα))
    exact matEq_trans
      (matMul_congr_right _ p.d p.d one hsub)
      (matEq_symm (embedOver_mul ord iγ iδ))
  have ht1 := hterm α₁ γ₁ iα₁ iγ₁
  have ht2 := hterm α₂ γ₂ iα₂ iγ₂
  have hcombE : matEq
      (matAdd
        (algMul p.enlarged.E p.d (embedOver p γ₁)
          (matSub (embedOver p α₁) (matMul V (embedOver p α₁) p.d p.d one) p.d one))
        (algMul p.enlarged.E p.d (embedOver p γ₂)
          (matSub (embedOver p α₂) (matMul V (embedOver p α₂) p.d p.d one) p.d one)) p.d one)
      p.enlarged.e p.d one ∈ theory M x := by
    ipra_derive [ord := t.source, iS := t.integral, iα₁, iα₂, iγ₁, iγ₂, ht1, ht2, hcomb]
    have f := basis_full_isf ord
    have i1 := integer_product ord.andE₂.andE₁ iγ₁ (integer_add iα₁ (integer_neg (integer_mul iS iα₁)))
    have i2 := integer_product ord.andE₂.andE₁ iγ₂ (integer_add iα₂ (integer_neg (integer_mul iS iα₂)))
    have hsum_emb := matEq_symm (embedOver_add ord i1 i2)
    have ssum := embedOver_spec ord (integer_add i1 i2)
    have hunit : _ ⊢[PRAAx] matEq (embedOver p (matAdd
        (algMul p.E p.d γ₁ (matSub α₁ (matMul S α₁ p.d p.d one) p.d one))
        (algMul p.E p.d γ₂ (matSub α₂ (matMul S α₂ p.d p.d one) p.d one)) p.d one))
        p.enlarged.e p.d one :=
      cancel_left f.andE₂ (ipra_chain matEq_trans [
        ssum.andE₂,
        scaleMat_congr_matEq (rationalEq_refl _) hcomb,
        matEq_symm (OrderProgram.basis_data (p := p) ord).andE₂.andE₂])
    exact ipra_chain matEq_trans [matAdd_congr_matEq ht1 ht2, hsum_emb, hunit]
  exact involutive_separates_of_skew_combination ordE iV actE eiα₁ eiα₂ eiγ₁ eiγ₂ hcombE

/-- Direct Hilbert 90 corollary from an original integral skew combination. -/
theorem enlarged_hilbert90_of_skew_combination {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I U r α₁ α₂ γ₁ γ₂ : PTm 1}
    (c : CyclicInclusion M x p q S P I two)
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (iα₁ : integerRect α₁ p.d one ∈ theory M x)
    (iα₂ : integerRect α₂ p.d one ∈ theory M x)
    (iγ₁ : integerRect γ₁ p.d one ∈ theory M x)
    (iγ₂ : integerRect γ₂ p.d one ∈ theory M x)
    (hcomb : matEq
      (matAdd (algMul p.E p.d γ₁ (matSub α₁ (matMul S α₁ p.d p.d one) p.d one))
        (algMul p.E p.d γ₂ (matSub α₂ (matMul S α₂ p.d p.d one) p.d one)) p.d one)
      p.e p.d one ∈ theory M x)
    (iu : integerRect U p.d one ∈ theory M x)
    (hr : le one r ∈ theory M x)
    (hn : matEq (inst2 (cyclicReader p q (transportMatrix p p S) P two) U (var 0))
      (scaleMat (natCode (pw r two)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let V := transportMatrix p p S
    let γ := twistedWitness p.enlarged.E V p.d U r two
    (integerRect γ p.d one ⋏ neg (RationalOrthogonalBasis.vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d U (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x :=
  c.hilbert90 (enlarged_separates_of_skew_combination t act iα₁ iα₂ iγ₁ iγ₂ hcomb) iu hr hn

private theorem matEq_neg_of_add_zero_isf {n : ℕ} {Δ : List (Fm PTm n)} {A B R C : PTm n}
    (h : Δ ⊢[PRAAx] matEq (matAdd A B R C) (zeroMat R C) R C) :
    Δ ⊢[PRAAx] matEq A (matNeg B R C) R C := by
  have h0 : Δ ⊢[PRAAx] matEq (matAdd (matAdd A B R C) (matNeg B R C) R C)
      (matAdd (zeroMat R C) (matNeg B R C) R C) R C :=
    matAdd_congr_matEq h (matEq_refl (matNeg B R C) R C)
  have h1 : Δ ⊢[PRAAx] matEq (matAdd (matAdd A B R C) (matNeg B R C) R C) A R C :=
    ipra_chain matEq_trans [
      matAdd_assoc A B (matNeg B R C) R C,
      matAdd_congr_matEq (matEq_refl A R C) (matAdd_neg_cancel B R C),
      matAdd_zero_right A R C]
  exact ipra_chain matEq_trans [matEq_symm h1, h0, matAdd_zero_left _ R C]

/-- Construct a `Separates` filter on `p.enlarged` from any two integral elements whose
skew differences satisfy `δ₁² + q₁·e = 0` and `δ₂² + q₂·e = 0` with `gcd q₁ q₂ = 1`. -/
theorem enlarged_separates_of_neg_squares_bezout {M : PRAModel} {x : M.V}
    {p : OrderProgram} {S α₁ α₂ q₁ q₂ : PTm 1}
    (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x)
    (hq₁ : le one q₁ ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd q₁ q₂ ≐ one) ∈ theory M x)
    (iα₁ : integerRect α₁ p.d one ∈ theory M x)
    (iα₂ : integerRect α₂ p.d one ∈ theory M x)
    (hsq₁ : matEq (matAdd
      (algMul p.E p.d (matSub α₁ (matMul S α₁ p.d p.d one) p.d one)
        (matSub α₁ (matMul S α₁ p.d p.d one) p.d one))
      (scaleMat (natCode q₁) p.e p.d one) p.d one) (zeroMat p.d one) p.d one ∈ theory M x)
    (hsq₂ : matEq (matAdd
      (algMul p.E p.d (matSub α₂ (matMul S α₂ p.d p.d one) p.d one)
        (matSub α₂ (matMul S α₂ p.d p.d one) p.d one))
      (scaleMat (natCode q₂) p.e p.d one) p.d one) (zeroMat p.d one) p.d one ∈ theory M x) :
    let u := bezoutPosLeft q₁ q₂
    let v := bezoutPosRight q₁ q₂
    let δ₁ := matSub α₁ (matMul S α₁ p.d p.d one) p.d one
    let δ₂ := matSub α₂ (matMul S α₂ p.d p.d one) p.d one
    let γ₁ := matNeg (scaleMat (natCode u) δ₁ p.d one) p.d one
    let γ₂ := scaleMat (natCode v) δ₂ p.d one
    let V := transportMatrix p p S
    Separates M x p.enlarged.E V p.d two
      (skewFilterLeft p.enlarged.E V p.d (embedOver p α₁) (embedOver p α₂)
        (embedOver p γ₁) (embedOver p γ₂))
      (skewFilterRight p.d p.enlarged.e (embedOver p α₁) (embedOver p α₂))
      (succ (succ two)) := by
  intro u v δ₁ δ₂ γ₁ γ₂ V
  have iγ₁ : integerRect γ₁ p.d one ∈ theory M x :=
    ipra_fact [iS := t.integral, iα₁] =>
      integer_neg (integer_scale u (integer_add iα₁ (integer_neg (integer_mul iS iα₁))))
  have iγ₂ : integerRect γ₂ p.d one ∈ theory M x :=
    ipra_fact [iS := t.integral, iα₂] =>
      integer_scale v (integer_add iα₂ (integer_neg (integer_mul iS iα₂)))
  have hcomb : matEq (matAdd (algMul p.E p.d γ₁ δ₁) (algMul p.E p.d γ₂ δ₂) p.d one)
      p.e p.d one ∈ theory M x := by
    ipra_derive [hcop, hq₁, hq₂, hsq₁, hsq₂]
    have hbez := bezout_pos_eq hcop hq₁ hq₂
    have hd1 : _ ⊢[PRAAx] matEq (algMul p.E p.d γ₁ δ₁)
        (scaleMat (natCode (u * q₁)) p.e p.d one) p.d one :=
      ipra_chain matEq_trans [
        matMul_congr_left δ₁ p.d p.d one (regRep_neg p.E p.d (scaleMat (natCode u) δ₁ p.d one)),
        matMul_neg_left _ δ₁ p.d p.d one,
        matNeg_congr_matEq (matMul_congr_left δ₁ p.d p.d one (regRep_scale (natCode u) p.E p.d δ₁)),
        matNeg_congr_matEq (scaleMat_mul_right (natCode u) (regRep p.E p.d δ₁) δ₁ p.d p.d one),
        matNeg_congr_matEq (scaleMat_congr_matEq (rationalEq_refl _) (matEq_neg_of_add_zero_isf hsq₁)),
        matNeg_congr_matEq (scaleMat_neg (natCode u) _ p.d one),
        matNeg_neg _ p.d one,
        nat_scale_mul u q₁ p.e p.d one]
    have hd2 : _ ⊢[PRAAx] matEq (algMul p.E p.d γ₂ δ₂)
        (matNeg (scaleMat (natCode (v * q₂)) p.e p.d one) p.d one) p.d one :=
      ipra_chain matEq_trans [
        matMul_congr_left δ₂ p.d p.d one (regRep_scale (natCode v) p.E p.d δ₂),
        scaleMat_mul_right (natCode v) (regRep p.E p.d δ₂) δ₂ p.d p.d one,
        scaleMat_congr_matEq (rationalEq_refl _) (matEq_neg_of_add_zero_isf hsq₂),
        scaleMat_neg (natCode v) _ p.d one,
        matNeg_congr_matEq (nat_scale_mul v q₂ p.e p.d one)]
    have hsplit : _ ⊢[PRAAx] matEq (scaleMat (natCode (u * q₁)) p.e p.d one)
        (matAdd (scaleMat (natCode (v * q₂)) p.e p.d one) p.e p.d one) p.d one :=
      ipra_chain matEq_trans [
        nat_scale_congr p.e p.d one hbez,
        matEq_symm (nat_scale_add (v * q₂) one p.e p.d one),
        matAdd_congr_matEq (matEq_refl _ p.d one) (scaleMat_one p.e p.d one)]
    exact ipra_chain matEq_trans [
      matAdd_congr_matEq hd1 hd2,
      matAdd_congr_matEq hsplit (matEq_refl _ p.d one),
      by ipra_mat_expr]
  exact enlarged_separates_of_skew_combination t act iα₁ iα₂ iγ₁ iγ₂ hcomb

end SkewFilter

-- ============================================================================
-- Section 4: Concrete unramified biquadratic genus order `ℤ[i] ⊗ 𝒪_{-d}`
-- ============================================================================

section BiquadraticGenus

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree-4 biquadratic order `ℤ[i] ⊗ 𝒪_{-d}` (`d + 1 = 4c`) as a `TraceOrder`. -/
def biquadraticGenusTraceOrder (c d : PTm n) : TraceOrder n :=
  (TraceOrder.binary zero).tensor (RationalQuadratic.certificate c d)

/-- The degree-4 biquadratic order `ℤ[i] ⊗ 𝒪_{-d}` as an `OrderProgram`. -/
def biquadraticGenusOrderProgram (c d : PTm 1) : OrderProgram :=
  traceToOrderProgram (biquadraticGenusTraceOrder c d) c

/-- For any prime `d` with `d + 1 = 4c`, `biquadraticGenusTraceOrder c d` carries valid
`orderData` of dimension `4` and entry bound `c`. -/
theorem biquadraticGenus_orderData {c d : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (disc : Γ ⊢[PRAAx] d + one ≐ two * two * c) :
    let L := biquadraticGenusTraceOrder c d
    Γ ⊢[PRAAx] orderData L.E L.a L.dim c := by
  intro L
  let B₀ := TraceOrder.binary (zero : PTm n)
  let Q := RationalQuadratic.certificate c d
  have hc : Γ ⊢[PRAAx] le one c :=
    OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) disc (le_add_left one d))
  have vB : Γ ⊢[PRAAx] B₀.valid := (TraceOrder.binary_marked zero).andE₁
  have vQ : Γ ⊢[PRAAx] Q.valid := RationalQuadratic.certificate_valid disc
  have vL : Γ ⊢[PRAAx] L.valid := TraceOrder.tensor_valid vB vQ
  have h2lt : Γ ⊢[PRAAx] lt two d := by
    refine .orE (lt_or_eq_of_le hd.andE₁) Prf.hyp0 ?_
    have h3 : ((two ≐ d) :: Γ) ⊢[PRAAx] succ (succ (succ zero)) ≐ two * two * c :=
      (by ipra_lc natEq Prf.hyp0 : _ ⊢[PRAAx] succ (succ (succ zero)) ≐ d + one).eqTrans disc.wk
    have hnot : ((two ≐ d) :: Γ) ⊢[PRAAx] neg (succ (succ (succ zero)) ≐ two * two * c) :=
      .orE (zero_or_succ c)
        (.impI (succ_ne_zero' _ (a := succ (succ zero))
          (Prf.hyp0.eqTrans (congrMul (.eqRefl (two * two)) Prf.hyp1 |>.eqTrans (mul_zero _)))))
        (by
          have hge : ((c ≐ succ (pred c)) :: (two ≐ d) :: Γ) ⊢[PRAAx]
              lt (succ (succ (succ zero))) (two * two * c) :=
            le_of_eq_add (d := two * two * pred c) (by ipra_lc 4 * natEq Prf.hyp0)
          exact .impI (lt_irrefl _ Fm.bot (lt_congr Prf.hyp0 (.eqRefl _) hge.wk)))
    exact .botE _ (hnot.impE h3)
  have hf : Γ ⊢[PRAAx] L.field :=
    (TraceOrder.Tower.quadratic hd vQ).binary_field zero PhiLower.prime_two h2lt
  have hu : Γ ⊢[PRAAx] integerRect L.a L.dim one :=
    integer_tensor vL.andE₁
      (TraceOrder.standard_unit (A := B₀) vB.andE₁ rfl)
      (TraceOrder.standard_unit (A := Q) vQ.andE₁ rfl)
  have he : Γ ⊢[PRAAx] RationalDeterminantFamily.boundedEntries L.E L.dim L.dim c :=
    tensor_height_one (RationalNegacyclic.basis_entries B₀.dim) (RationalQuadratic.basis_entries hc)
  exact .andI hf (.andI vL.andE₂.andE₂.andE₁ (.andI hu (.andI he vL.andE₁)))

private theorem pw_two_one : Γ ⊢[PRAAx] pw two (succ (zero : PTm n)) ≐ two :=
  (pw_succ two zero).eqTrans ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))

private theorem quadratic_conj_omega :
    Γ ⊢[PRAAx] matEq
      (matMul RationalQuadratic.conjugation (stdCol two one) two two one)
      (matSub (stdCol two zero) (stdCol two one) two one) two one := by
  have h0lt2 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
  have h1lt2 : Γ ⊢[PRAAx] lt (one : PTm n) two := le_refl two
  have h0lt1 : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hne01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt h0lt1
  have hne10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm hne01
  have hcol : Γ ⊢[PRAAx] matEq
      (colOfMat RationalQuadratic.conjugation one two)
      (matSub (stdCol two zero) (stdCol two one) two one) two one :=
    RationalTwoByTwo.column_eq
      (rationalEq_trans
        (rationalEq_of_eq ((colOfMat_at _ one two zero h0lt2).eqTrans (at01 _ _ _ _)))
        (rationalEq_symm (rationalEq_trans
          (rationalEq_of_eq ((matSub_at _ _ two one zero zero h0lt2 h0lt1).eqTrans
            (RationalDivision.subtract_congr
              (stdCol_diag two zero zero h0lt2 h0lt2 (.eqRefl zero))
              (stdCol_off two one zero h0lt2 h1lt2 hne01))))
          (rationalEq_trans (rationalEq_of_eq (subtract_zero_right scalarOne))
            (rationalEq_recode scalarOne)))))
      (rationalEq_trans
        (rationalEq_of_eq ((colOfMat_at _ one two one h1lt2).eqTrans (at11 _ _ _ _)))
        (rationalEq_symm (rationalEq_trans
          (rationalEq_of_eq ((matSub_at _ _ two one one zero h1lt2 h0lt1).eqTrans
            (RationalDivision.subtract_congr
              (stdCol_off two zero one h1lt2 h0lt2 hne10)
              (stdCol_diag two one one h1lt2 h1lt2 (.eqRefl one)))))
          (rationalEq_add_zero_left _))))
  exact matEq_trans (matMul_stdCol RationalQuadratic.conjugation two two one h1lt2) hcol

private theorem simpleTensor_congr {h k x x' y y' : PTm n}
    (pos : Γ ⊢[PRAAx] le one (h * k))
    (hx : Γ ⊢[PRAAx] matEq x x' h one)
    (hy : Γ ⊢[PRAAx] matEq y y' k one) :
    Γ ⊢[PRAAx] matEq (simpleTensor x y h k) (simpleTensor x' y' h k) (h * k) one :=
  ipra_chain matEq_trans [
    simple_vector x y pos,
    tensor_vectors hx hy,
    matEq_symm (simple_vector x' y' pos)]

private theorem kron_mul_simpleTensor {h k : PTm n} (A B x y : PTm n)
    (pos : Γ ⊢[PRAAx] le one (h * k)) :
    Γ ⊢[PRAAx] matEq
      (matMul (matKron A B h h k k) (simpleTensor x y h k) (h * k) (h * k) one)
      (simpleTensor (matMul A x h h one) (matMul B y k k one) h k) (h * k) one := by
  have hm := matMul_matKron (Γ := Γ) A B x y h h one k k one
  ipra_rw [one_mul (one : PTm n)] at hm using [RationalMatrixAlgebra.subst_matEq,
    RationalMatrixAlgebra.subst_matMul]
  exact ipra_chain matEq_trans [
    matMul_congr_right (matKron A B h h k k) (h * k) (h * k) one (simple_vector x y pos),
    hm,
    matEq_symm (simple_vector (matMul A x h h one) (matMul B y k k one) pos)]

private theorem binaryZero_unit_fixed :
    let B₀ := TraceOrder.binary (zero : PTm n)
    Γ ⊢[PRAAx] matEq (matMul B₀.C B₀.a B₀.dim B₀.dim one) B₀.a B₀.dim one := by
  intro B₀
  have hp2 := pw_two_one (Γ := Γ)
  change Γ ⊢[PRAAx] matEq
    (matMul (RationalNegacyclic.conjugation (pw two (succ zero)))
      (stdCol (pw two (succ zero)) zero) (pw two (succ zero)) (pw two (succ zero)) one)
    (stdCol (pw two (succ zero)) zero) (pw two (succ zero)) one
  ipra_rw [hp2] using [RationalMatrixAlgebra.subst_matEq, RationalMatrixAlgebra.subst_matMul,
    RationalNegacyclic.subst_conjugation, RationalStarAlgebraTraceForm.subst_stdCol]
  exact binaryZero_conj_e0

private theorem simpleTensor_sub_right {h k : PTm n} (x y z : PTm n)
    (pos : Γ ⊢[PRAAx] le one (h * k)) :
    Γ ⊢[PRAAx] matEq
      (matSub (simpleTensor x y h k) (simpleTensor x z h k) (h * k) one)
      (simpleTensor x (matSub y z k one) h k) (h * k) one := by
  have hneg := RationalKroneckerProduct.matKron_neg_right (Γ := Γ) x z h one k one
  have hadd := RationalKroneckerProduct.matKron_add_right (Γ := Γ) x y (matNeg z k one) h one k one
  ipra_rw [one_mul (one : PTm n)] at hneg using [RationalMatrixAlgebra.subst_matEq,
    RationalBlockTriangular.subst_matNeg]
  ipra_rw [one_mul (one : PTm n)] at hadd using [RationalMatrixAlgebra.subst_matEq,
    RationalBlockTriangular.subst_matAdd]
  exact ipra_chain matEq_trans [
    matSub_congr_matEq (simple_vector x y pos) (simple_vector x z pos),
    matAdd_congr_matEq (matEq_refl _ (h * k) one) (matEq_symm hneg),
    matEq_symm hadd,
    matEq_symm (simple_vector x (matSub y z k one) pos)]

private theorem simpleTensor_neg_scale_right {h k : PTm n} (s x y : PTm n)
    (pos : Γ ⊢[PRAAx] le one (h * k)) :
    Γ ⊢[PRAAx] matEq
      (simpleTensor x (matNeg (scaleMat s y k one) k one) h k)
      (matNeg (scaleMat s (simpleTensor x y h k) (h * k) one) (h * k) one) (h * k) one := by
  have hneg := RationalKroneckerProduct.matKron_neg_right (Γ := Γ) x (scaleMat s y k one) h one k one
  have hsc := RationalKroneckerProduct.matKron_scale_right (Γ := Γ) s x y h one k one
  ipra_rw [one_mul (one : PTm n)] at hneg using [RationalMatrixAlgebra.subst_matEq,
    RationalBlockTriangular.subst_matNeg]
  ipra_rw [one_mul (one : PTm n)] at hsc using [RationalMatrixAlgebra.subst_matEq,
    RationalMatrixScaling.subst_scaleMat]
  exact ipra_chain matEq_trans [
    simple_vector x (matNeg (scaleMat s y k one) k one) pos,
    hneg,
    matNeg_congr_matEq hsc,
    matNeg_congr_matEq (scaleMat_congr_matEq (rationalEq_refl s) (matEq_symm (simple_vector x y pos)))]

/-- Explicit 4-term `Separates` filter on the computed maximal overorder of
`ℤ[i] ⊗ 𝒪_{-d}` (`prime d`, `d + 1 = 4c`) for the involution fixing `ℚ(√(+d))`. -/
theorem biquadraticGenus_enlarged_separates {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let L := biquadraticGenusTraceOrder c d
    let p := biquadraticGenusOrderProgram c d
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let Q := RationalQuadratic.certificate c d
    let α₁ := B₀.extend Q (TraceOrder.binaryUnit zero)
    let α₂ := simpleTensor B₀.a (stdCol two one) B₀.dim two
    let δ₁ := matSub α₁ (matMul L.C α₁ L.dim L.dim one) L.dim one
    let δ₂ := matSub α₂ (matMul L.C α₂ L.dim L.dim one) L.dim one
    let γ₁ := matNeg (scaleMat (natCode c) δ₁ L.dim one) L.dim one
    let V := transportMatrix p p L.C
    Separates M x p.enlarged.E V p.d two
      (skewFilterLeft p.enlarged.E V p.d (embedOver p α₁) (embedOver p α₂)
        (embedOver p γ₁) (embedOver p δ₂))
      (skewFilterRight p.d p.enlarged.e (embedOver p α₁) (embedOver p α₂))
      (succ (succ two)) := by
  intro L p B₀ Q α₁ α₂ δ₁ δ₂ γ₁ V
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd, disc] => biquadraticGenus_orderData hd disc
  have hvalidL : L.valid ∈ theory M x :=
    ipra_fact [disc] =>
      TraceOrder.tensor_valid (TraceOrder.binary_marked zero).andE₁
        (RationalQuadratic.certificate_valid disc)
  have hunitL : matEq (matMul L.C L.a L.dim L.dim one) L.a L.dim one ∈ theory M x :=
    ipra_fact [vL := hvalidL] =>
      matEq_trans (kron_mul_simpleTensor B₀.C Q.C B₀.a Q.a vL.andE₁)
        (simpleTensor_congr vL.andE₁ binaryZero_unit_fixed quadratic_conj_e0)
  have hgen : UnitalTransport M x p p L.C :=
    ⟨hord, hord, ipra_fact [v := hvalidL] => v.andE₂.andE₂.andE₂.andE₁, hunitL⟩
  have act : respects L.E L.C L.dim ∈ theory M x :=
    ipra_fact [v := hvalidL] => starAlg_respects v.andE₂.andE₁
  have iα₁ : integerRect α₁ L.dim one ∈ theory M x :=
    ipra_fact [v := hvalidL] =>
      integer_tensor v.andE₁
        (RationalNegacyclic.integer_standard
          (le_congr (congrSucc (pw_zero two)).eqSymm pw_two_one.eqSymm (le_refl two)))
        (TraceOrder.standard_unit (A := Q) Common.one_le_two rfl)
  have iα₂ : integerRect α₂ L.dim one ∈ theory M x :=
    ipra_fact [v := hvalidL] =>
      integer_tensor v.andE₁
        (TraceOrder.standard_unit (A := B₀) (pw_one_le Common.one_le_two (succ zero)) rfl)
        (RationalNegacyclic.integer_standard (le_refl two))
  have iδ₁ : integerRect δ₁ L.dim one ∈ theory M x :=
    ipra_fact [iS := hgen.integral, iα₁] =>
      integer_add iα₁ (integer_neg (integer_mul iS iα₁))
  have iδ₂ : integerRect δ₂ L.dim one ∈ theory M x :=
    ipra_fact [iS := hgen.integral, iα₂] =>
      integer_add iα₂ (integer_neg (integer_mul iS iα₂))
  have iγ₁ : integerRect γ₁ L.dim one ∈ theory M x :=
    ipra_fact [iδ₁] => integer_neg (integer_scale c iδ₁)
  have hcomb : matEq (matAdd (algMul L.E L.dim γ₁ δ₁) (algMul L.E L.dim δ₂ δ₂) L.dim one)
      L.a L.dim one ∈ theory M x := by
    ipra_derive [disc, vL := hvalidL]
    let ctx : List (Fm PTm 1) := [d + one ≐ two * two * c, L.valid]
    have vB := (TraceOrder.binary_marked (Γ := ctx) (zero : PTm 1)).andE₁
    have vQ := RationalQuadratic.certificate_valid disc
    have him := (TraceOrder.tensor_marked (TraceOrder.binary_marked (zero : PTm 1)) vQ).andE₂
    -- δ₁ = α₁ - (-α₁) = 2α₁, and α₁² = -e_L, so δ₁² = -4 e_L
    have hSα₁ : ctx ⊢[PRAAx] matEq (matMul L.C α₁ L.dim L.dim one) (matNeg α₁ L.dim one) L.dim one :=
      him.andE₂
    have hδ₁_eq : ctx ⊢[PRAAx] matEq δ₁ (scaleMat (natCode two) α₁ L.dim one) L.dim one :=
      ipra_chain matEq_trans [
        matSub_congr_matEq (matEq_refl α₁ L.dim one) hSα₁,
        (by ipra_mat_expr : ctx ⊢[PRAAx] matEq
          (matSub α₁ (matNeg α₁ L.dim one) L.dim one) (matAdd α₁ α₁ L.dim one) L.dim one),
        matAdd_congr_matEq (matEq_symm (scaleMat_one α₁ L.dim one)) (matEq_symm (scaleMat_one α₁ L.dim one)),
        nat_scale_add one one α₁ L.dim one,
        nat_scale_congr α₁ L.dim one (by ipra_ring : ctx ⊢[PRAAx] one + one ≐ two)]
    have hδ₁_sq : ctx ⊢[PRAAx] matEq (algMul L.E L.dim δ₁ δ₁)
        (matNeg (scaleMat (natCode (two * two)) L.a L.dim one) L.dim one) L.dim one :=
      ipra_chain matEq_trans [
        matEq_matMul (regRep_congr_matEq hδ₁_eq) hδ₁_eq,
        matMul_congr_left _ L.dim L.dim one (regRep_scale (natCode two) L.E L.dim α₁),
        scaleMat_mul_right (natCode two) (regRep L.E L.dim α₁) _ L.dim L.dim one,
        scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left (natCode two) (regRep L.E L.dim α₁) α₁ L.dim L.dim one),
        nat_scale_mul two two (algMul L.E L.dim α₁ α₁) L.dim one,
        scaleMat_congr_matEq (rationalEq_refl _) him.andE₁,
        scaleMat_neg (natCode (two * two)) L.a L.dim one]
    have hterm1 : ctx ⊢[PRAAx] matEq (algMul L.E L.dim γ₁ δ₁)
        (scaleMat (natCode (two * two * c)) L.a L.dim one) L.dim one :=
      ipra_chain matEq_trans [
        matMul_congr_left δ₁ L.dim L.dim one (regRep_neg L.E L.dim (scaleMat (natCode c) δ₁ L.dim one)),
        matMul_neg_left _ δ₁ L.dim L.dim one,
        matNeg_congr_matEq (matMul_congr_left δ₁ L.dim L.dim one (regRep_scale (natCode c) L.E L.dim δ₁)),
        matNeg_congr_matEq (scaleMat_mul_right (natCode c) (regRep L.E L.dim δ₁) δ₁ L.dim L.dim one),
        matNeg_congr_matEq (scaleMat_congr_matEq (rationalEq_refl _) hδ₁_sq),
        matNeg_congr_matEq (scaleMat_neg (natCode c) _ L.dim one),
        matNeg_neg _ L.dim one,
        nat_scale_mul c (two * two) L.a L.dim one,
        nat_scale_congr L.a L.dim one (mul_comm c (two * two))]
    -- δ₂ = 1 ⊗ (2ω - 1), and (2ω - 1)² = -d·e_Q, so δ₂² = -d·e_L
    let ω : PTm 1 := stdCol two one
    let eQ : PTm 1 := stdCol two zero
    let JQ : PTm 1 := matSub (scaleMat (natCode two) ω two one) eQ two one
    have hδ₂_eq : ctx ⊢[PRAAx] matEq δ₂ (simpleTensor B₀.a JQ B₀.dim two) L.dim one := by
      have hSα₂ : ctx ⊢[PRAAx] matEq (matMul L.C α₂ L.dim L.dim one)
          (simpleTensor B₀.a (matSub eQ ω two one) B₀.dim two) L.dim one :=
        matEq_trans (kron_mul_simpleTensor B₀.C Q.C B₀.a ω vL.andE₁)
          (simpleTensor_congr vL.andE₁ binaryZero_unit_fixed quadratic_conj_omega)
      have hsub_eq : ctx ⊢[PRAAx] matEq (matSub ω (matSub eQ ω two one) two one) JQ two one :=
        ipra_chain matEq_trans [
          (by ipra_mat_expr : ctx ⊢[PRAAx] matEq
            (matSub ω (matSub eQ ω two one) two one)
            (matSub (matAdd ω ω two one) eQ two one) two one),
          matSub_congr_matEq
            (matAdd_congr_matEq (matEq_symm (scaleMat_one ω two one)) (matEq_symm (scaleMat_one ω two one)))
            (matEq_refl eQ two one),
          matSub_congr_matEq (nat_scale_add one one ω two one) (matEq_refl eQ two one),
          matSub_congr_matEq (nat_scale_congr ω two one (by ipra_ring : ctx ⊢[PRAAx] one + one ≐ two)) (matEq_refl eQ two one)]
      exact ipra_chain matEq_trans [
        matSub_congr_matEq (matEq_refl α₂ L.dim one) hSα₂,
        simpleTensor_sub_right B₀.a ω (matSub eQ ω two one) vL.andE₁,
        simpleTensor_congr vL.andE₁ (matEq_refl B₀.a B₀.dim one) hsub_eq]
    have hJQ_sq : ctx ⊢[PRAAx] matEq (algMul Q.E two JQ JQ)
        (matNeg (scaleMat (natCode d) eQ two one) two one) two one := by
      have hAlgQ := (RationalQuadratic.algebra (Γ := ctx) c).andE₁
      have h0lt2 : ctx ⊢[PRAAx] lt (zero : PTm 1) two := by ipra_le!
      have h1lt2 : ctx ⊢[PRAAx] lt (one : PTm 1) two := le_refl two
      have h0lt1 : ctx ⊢[PRAAx] lt (zero : PTm 1) one := le_refl one
      have hne01 : ctx ⊢[PRAAx] neg ((zero : PTm 1) ≐ one) := Common.ne_of_lt h0lt1
      have hne10 : ctx ⊢[PRAAx] neg ((one : PTm 1) ≐ zero) := Order.ne_symm hne01
      have hw2 : ctx ⊢[PRAAx] matEq (algMul Q.E two ω ω)
          (matSub ω (scaleMat (natCode c) eQ two one) two one) two one :=
        ipra_chain matEq_trans [
          matMul_congr_left ω two two one
            (matEq_trans (regRep_stdCol Q.E two one h1lt2)
              (matEq_of_eq (RationalQuadratic.basis_one c))),
          matMul_stdCol (RationalQuadratic.companion c) two two one h1lt2,
          RationalTwoByTwo.column_eq
            (rationalEq_trans
              (rationalEq_of_eq ((colOfMat_at _ one two zero h0lt2).eqTrans (at01 _ _ _ _)))
              (rationalEq_symm (rationalEq_trans
                (rationalEq_of_eq ((matSub_at _ _ two one zero zero h0lt2 h0lt1).eqTrans
                  (RationalDivision.subtract_congr
                    (stdCol_off two one zero h0lt2 h1lt2 hne01)
                    ((scaleMat_at (natCode c) eQ two one zero zero h0lt2 h0lt1).eqTrans
                      (multiply_congr (.eqRefl _) (stdCol_diag two zero zero h0lt2 h0lt2 (.eqRefl zero)))))))
                (rationalEq_trans (rationalEq_add_zero_left _)
                  (rationalEq_negative_congr (rationalEq_multiply_one_right (natCode c)))))))
            (rationalEq_trans
              (rationalEq_of_eq ((colOfMat_at _ one two one h1lt2).eqTrans (at11 _ _ _ _)))
              (rationalEq_symm (rationalEq_trans
                (rationalEq_of_eq ((matSub_at _ _ two one one zero h1lt2 h0lt1).eqTrans
                  (RationalDivision.subtract_congr
                    (stdCol_diag two one one h1lt2 h1lt2 (.eqRefl one))
                    ((scaleMat_at (natCode c) eQ two one one zero h1lt2 h0lt1).eqTrans
                      (multiply_congr (.eqRefl _) (stdCol_off two zero one h1lt2 h0lt2 hne10))))))
                (rationalEq_trans
                  (rationalEq_subtract_congr (rationalEq_refl _)
                    (rationalEq_multiply_zero_right (rationalEq_refl _)))
                  (rationalEq_trans (rationalEq_of_eq (subtract_zero_right _))
                    (rationalEq_recode _))))))]
      have hcommQ := RationalQuadratic.algebra (Γ := ctx) c
      have h2w : ctx ⊢[PRAAx] matEq (algMul Q.E two ω eQ) ω two one :=
        matEq_trans (algMul_comm hcommQ ω eQ)
          (matEq_trans (matMul_congr_left ω two two one (isRatAlg_leftUnit hAlgQ)) (matMul_id_left ω two one))
      have hJe : ctx ⊢[PRAAx] matEq (algMul Q.E two JQ eQ) JQ two one :=
        matEq_trans (algMul_comm hcommQ JQ eQ)
          (matEq_trans (matMul_congr_left JQ two two one (isRatAlg_leftUnit hAlgQ)) (matMul_id_left JQ two one))
      have h2w_add : ctx ⊢[PRAAx] matEq
          (matAdd (scaleMat (natCode two) ω two one) (scaleMat (natCode two) ω two one) two one)
          (scaleMat (natCode (two * two)) ω two one) two one :=
        matEq_trans (nat_scale_add two two ω two one)
          (nat_scale_congr ω two one (by ipra_ring : ctx ⊢[PRAAx] two + two ≐ two * two))
      have h4w : ctx ⊢[PRAAx] matEq (algMul Q.E two JQ (scaleMat (natCode two) ω two one))
          (matSub (scaleMat (natCode (two * two)) (algMul Q.E two ω ω) two one)
            (scaleMat (natCode two) ω two one) two one) two one :=
        ipra_chain matEq_trans [
          algMul_comm hcommQ JQ _,
          matMul_congr_left JQ two two one (regRep_scale (natCode two) Q.E two ω),
          scaleMat_mul_right (natCode two) (regRep Q.E two ω) JQ two two one,
          scaleMat_congr_matEq (rationalEq_refl _) (matMul_sub_right (regRep Q.E two ω) _ eQ two two one),
          scaleMat_sub (natCode two) _ _ two one,
          matSub_congr_matEq
            (ipra_chain matEq_trans [
              scaleMat_congr_matEq (rationalEq_refl _)
                (ipra_chain matEq_trans [
                  algMul_comm hcommQ ω _,
                  matMul_congr_left ω two two one (regRep_scale (natCode two) Q.E two ω),
                  scaleMat_mul_right (natCode two) (regRep Q.E two ω) ω two two one]),
              nat_scale_mul two two (algMul Q.E two ω ω) two one])
            (scaleMat_congr_matEq (rationalEq_refl _) h2w)]
      have h4c : ctx ⊢[PRAAx] matEq (scaleMat (natCode (two * two)) (algMul Q.E two ω ω) two one)
          (matSub (scaleMat (natCode (two * two)) ω two one)
            (scaleMat (natCode (two * two * c)) eQ two one) two one) two one :=
        ipra_chain matEq_trans [
          scaleMat_congr_matEq (rationalEq_refl _) hw2,
          scaleMat_sub (natCode (two * two)) _ _ two one,
          matSub_congr_matEq (matEq_refl _ _ _) (nat_scale_mul (two * two) c eQ two one)]
      have hd1 : ctx ⊢[PRAAx] matEq (matAdd eQ (scaleMat (natCode d) eQ two one) two one)
          (scaleMat (natCode (two * two * c)) eQ two one) two one :=
        ipra_chain matEq_trans [
          matAdd_congr_matEq (matEq_symm (scaleMat_one eQ two one)) (matEq_refl _ two one),
          nat_scale_add one d eQ two one,
          nat_scale_congr eQ two one ((add_comm one d).eqTrans disc)]
      have hsum0 : ctx ⊢[PRAAx] matEq (matAdd (algMul Q.E two JQ JQ) (scaleMat (natCode d) eQ two one) two one)
          (zeroMat two one) two one :=
        ipra_chain matEq_trans [
          matAdd_congr_matEq
            (ipra_chain matEq_trans [
              matMul_sub_right (regRep Q.E two JQ) _ eQ two two one,
              matSub_congr_matEq h4w hJe,
              by ipra_mat_expr,
              matSub_congr_matEq (matAdd_congr_matEq h4c (matEq_refl eQ two one)) h2w_add])
            (matEq_refl _ two one),
          by ipra_mat_expr,
          matSub_congr_matEq hd1 (matEq_refl _ two one),
          matSub_self _ two one]
      exact matEq_neg_of_add_zero_isf hsum0
    have hterm2 : ctx ⊢[PRAAx] matEq (algMul L.E L.dim δ₂ δ₂)
        (matNeg (scaleMat (natCode d) L.a L.dim one) L.dim one) L.dim one := by
      have hact := matEq_trans (tensor_action B₀.E Q.E B₀.a JQ vL.andE₁)
        (matKron_congr_matEq (isRatAlg_leftUnit vB.andE₂.andE₁.andE₁.andE₁) (matEq_refl _ two two))
      exact ipra_chain matEq_trans [
        matEq_matMul (regRep_congr_matEq hδ₂_eq) hδ₂_eq,
        matMul_congr_left _ L.dim L.dim one hact,
        kron_mul_simpleTensor (identityMat B₀.dim) (regRep Q.E two JQ) B₀.a JQ vL.andE₁,
        simpleTensor_congr vL.andE₁ (matMul_id_left B₀.a B₀.dim one) hJQ_sq,
        simpleTensor_neg_scale_right (natCode d) B₀.a eQ vL.andE₁]
    have hd1 : ctx ⊢[PRAAx] matEq (scaleMat (natCode (two * two * c)) L.a L.dim one)
        (matAdd (scaleMat (natCode d) L.a L.dim one) L.a L.dim one) L.dim one :=
      ipra_chain matEq_trans [
        nat_scale_congr L.a L.dim one disc.eqSymm,
        matEq_symm (nat_scale_add d one L.a L.dim one),
        matAdd_congr_matEq (matEq_refl _ L.dim one) (scaleMat_one L.a L.dim one)]
    exact ipra_chain matEq_trans [
      matAdd_congr_matEq hterm1 hterm2,
      matAdd_congr_matEq hd1 (matEq_refl _ L.dim one),
      by ipra_mat_expr]
  exact enlarged_separates_of_skew_combination hgen act iα₁ iα₂ iγ₁ iδ₂ hcomb

end BiquadraticGenus

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
