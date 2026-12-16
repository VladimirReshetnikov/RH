import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceKernel

/-! # A rational right inverse on the common line kernel

Recover one signed coefficient vector for each column of the
input and divide by the original common denominator. This also
works at a supplied scale, including denominator one. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDeterminantPrimeIntegral (integral_normalize subst_integral)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalArithmetic (represents subst_represents)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalColumnDenominator (columns subst_columns at_column at_row normalized scale numerators cleared)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalRepresentations (represents_multiply)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalSignedCommonDenominator (sum_normalize)
open RationalMatrixAlgebra
open SpreadRamifiedArray (unpack)
open SpreadRamifiedTensor (basis combination data combination_at subst_data subst_val)
open SpreadTensorMatrix (rational signed_entry subst_rational)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weight (c z f P D i j : PTm n) :=
  normalize (unpack.val i (recover c z f (entry P j))) D

private def weightBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  weight (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b) (sndT b) (var 0) (var 1)

def solveAt (c z f k P D : PTm n) :=
  table weightBody (c*pw z f) k (pairT (pairT c (pairT z f)) (pairT P D))

def solve (c z f Y k : PTm n) :=
  let m := c*pw (succ z) f
  solveAt c z f k (numerators Y m k) (scale Y m k)

ipra_subst weight
ipra_subst solveAt
ipra_subst solve [RationalColumnDenominator.subst_numerators,RationalColumnDenominator.subst_scale]

theorem solveAt_entry (c z f k P D i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (c*pw z f)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (solveAt c z f k P D) i j ≐
      normalize (unpack.val i (recover c z f (entry P j))) D := by
  refine (table_lookup weightBody _ _ (pairT (pairT c (pairT z f)) (pairT P D)) i j hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] _ ≐ weight c z f P D i j
  ipra_eval [weightBody,subst_weight]

private theorem summand (c z f k P D i j l : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f)) (hj : Γ ⊢[PRAAx] lt j k)
    (hl : Γ ⊢[PRAAx] lt l (c*pw z f)) :
    let W := solveAt c z f k P D
    let x := recover c z f (entry P j)
    Γ ⊢[PRAAx] represents (inst2 columnBody l (columnData W (entry (rational c z f) i) j))
      (combination.val l (data c z f i x)) D := by
  intro W x
  have eq := (column_body_at (Γ := Γ) W (entry (rational c z f) i) j l).eqTrans
    (multiply_congr (signed_entry c z f i l hi hl) (solveAt_entry c z f k P D l j hl hj))
  exact scalar_congr eq.eqSymm (ZT.derive (combination_at c z f i x l).symm) (one_mul D)
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ (le_refl one))
      (normalize_preserves_value _ _ hd))

private theorem product_entry (c z f k P D i j : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f)) (hj : Γ ⊢[PRAAx] lt j k) :
    let W := solveAt c z f k P D
    let x := recover c z f (entry P j)
    Γ ⊢[PRAAx] cell (matMul (rational c z f) W (c*pw (succ z) f) (c*pw z f) k) i j ≐
      normalize (combination.sum (c*pw z f) (data c z f i x)) D := by
  intro W x
  refine (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  apply sum_normalize columnBody combination _ (columnData W (entry (rational c z f) i) j) _ D hd
  unfold W x
  ipra_enter [hl] with [hd,hi,hj] using [subst_represents,subst_data,subst_val,subst_recover,
    subst_columnData,subst_solveAt,subst_entry,subst_rational]
  exact summand _ _ _ _ _ _ _ _ _ hd hi hj hl

theorem solveAt_spec (c z f Y k P D : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (hd : Γ ⊢[PRAAx] le one D)
    (cols : Γ ⊢[PRAAx] columns Y (c*pw (succ z) f) k P D)
    (h : Γ ⊢[PRAAx] kernel c z f Y k) :
    let m := c*pw (succ z) f
    Γ ⊢[PRAAx] matEq (matMul (rational c z f) (solveAt c z f k P D) m (c*pw z f) k) Y m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hc,hz,hd,cols,h] using [subst_matMul,subst_solveAt,subst_columns,
    subst_kernel,subst_cell,subst_rational,subst_rationalEq]
  ipra_scope [i,j] sh Δ shifting [c,z,f,k,P,D]
  have col := at_column cols hj
  have ok := numerator_constraints _ _ _ _ _ _ _ _ hj hd col h
  have span := ZT.toZ_eq (integral_span _ _ _ _ _ hc hz ok hi)
  rw [unpack_coordinate] at span
  exact rationalEq_trans (rationalEq_of_eq (product_entry c' z' f' k' P' D' i j hd hi hj))
    (normalized hd (scalar_congr (.eqRefl _) (ZT.derive span.symm) (.eqRefl _) (at_row col hi)))

theorem solveAt_integral (p c z f k P D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D) (unit : Γ ⊢[PRAAx] neg (dvd p D)) :
    Γ ⊢[PRAAx] integralRect p (solveAt c z f k P D) (c*pw z f) k := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,hd,unit] using [subst_prime,subst_integral,subst_cell,subst_solveAt]
  ipra_scope [i,j] sh Δ shifting [c,z,f,k,P,D]
  exact integral_congr (.eqRefl _) (solveAt_entry c' z' f' k' P' D' i j hi hj).eqSymm
    (integral_normalize _ _ _ hp hd unit)

/-- A single computed coefficient matrix works for every output row.
The reverse implication tests that same matrix, so there is no
existential choice of coefficients outside the arithmetic proof. -/
theorem kernel_iff_solved (c z f Y k : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    let m := c*pw (succ z) f
    let eq := matEq (matMul (rational c z f) (solve c z f Y k) m (c*pw z f) k) Y m k
    Γ ⊢[PRAAx] (kernel c z f Y k ⟶ eq) ⋏ (eq ⟶ kernel c z f Y k) := by
  intro m eq
  have rep := cleared (Γ := Γ) Y m k
  exact .andI (.impI (solveAt_spec c z f Y k _ _ hc.wk hz.wk rep.andE₁.wk rep.andE₂.wk .hyp0))
    (.impI (image_in_kernel c z f Y k _ hc.wk hz.wk .hyp0))

#print axioms solveAt_spec
#print axioms solveAt_integral
#print axioms kernel_iff_solved

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
