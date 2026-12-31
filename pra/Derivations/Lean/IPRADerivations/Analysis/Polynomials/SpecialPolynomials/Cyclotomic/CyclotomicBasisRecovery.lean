import IPRADerivations.Algebra.QuadraticBlockCoordinates
import IPRADerivations.Algebra.QuadraticBlockSum
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSignedColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisInput

/-! # Recovering arbitrary cyclotomic input matrices from the basis

For a column W of UVφ(P) quadratic coefficients, the sum of the
basis matrices with weights W is exactly the regular representation
of the UV polynomials obtained by reading W in consecutive slices. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (block_coordinates linear linear_block slices sliceArgs)
open CyclotomicTraceDerivative (integral_basis)
open CyclotomicPowerMatrix (powerMatrix power_matrix_at)
open CyclotomicProgramTable (cyclotomicRow cyclotomic_row_length cyclotomic_row_shape)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianSignedAction (row)
open QuadraticMonicBlocks (regular regularArgs regular_at)
open RationalMonicAction (signedEntry signed_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem input_weight (P U V x p u k i h j l : PTm n)
    (hj : Γ ⊢[PRAAx] lt j V) (hk : Γ ⊢[PRAAx] lt k (phi P))
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm (basisInput.cell (i*phi P+h) (j*phi P+l)
      (pairT p (pairT (u*phi P+k) (frameArgs P U V x))))
      ⟨ZT.ofNat (eqb u (i*V+j)) * row.val k (pairT h (powerAction P l)),ZT.ofNat zero⟩ := by
  have e := input_read (Γ := Γ) P U V x p (u*phi P+k) (i*phi P+h) (j*phi P+l)
  have d := block_coordinates powerMatrix V (phi P) P p u k i h j l hj hk hh hl
  have s := power_matrix_at (Γ := Γ) P k h l
  have v := power_row P h k l hh hk hl
  refine .andI (ZT.eq_trans e.andE₁ (ZT.eq_trans d.andE₁ ?_))
    (ZT.eq_trans e.andE₂ (ZT.eq_trans d.andE₂ ?_))
  · ipra_zlc [scale] ZT.toZ Γ (ZT.ofNat (eqb u (i*V+j))) * (s.andE₁ - v)
  · ipra_zlc [scale] ZT.toZ Γ (ZT.ofNat (eqb u (i*V+j))) * s.andE₂

theorem column_dot (f : ZB) (P h l y : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] ZT.eq (signedEntry f (cyclotomicRow P) (phi P) h l y)
      (ZB.dot row f (phi P) (pairT h (powerAction P l)) y) := by
  have e := cyclotomic_degree_phi P hp
  have shape := cyclotomic_row_shape (Γ := Γ) P
  ipra_rw [e] at shape using [subst_rowShape]
  exact signed_column f _ _ h l y (integral_basis _ hp)
    ((cyclotomic_row_length P).eqTrans e) shape hh hl

theorem input_linear (W : QBody) (a b : ZT n) (P U V x p i h j l r y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      (linear basisInput W a b (U*V*phi P) (i*phi P+h) (j*phi P+l) r p (frameArgs P U V x) y)
      ((regular (slices W)).cell (i*phi P+h) (j*phi P+l)
        (regularArgs (cyclotomicRow P) (phi P) V (sliceArgs (phi P) r y))) := by
  have e := linear_block basisInput W row a b (U*V) (phi P) (i*V+j)
    (i*phi P+h) (j*phi P+l) r p (frameArgs P U V x) y (pairT h (powerAction P l))
    (Order.mul_add_lt_mul hi hj) (by
      ipra_enter [_hu,hk] with [hj,hh,hl] using [frameArgs,subst_pairT,subst_powerAction,phi]
      ipra_scope [u,k] sh Δ
      exact input_weight (sh P) (sh U) (sh V) (sh x) (sh p) u k (sh i) (sh h) (sh j) (sh l)
        hj hk hh hl)
  let w := sliceArgs (phi P) r y
  have d := regular_at (slices W) (cyclotomicRow P) (phi P) V w i j h l hh hl
  have z (f : ZB) := column_dot f P h l (pairT (i*V+j) w) hp hh hl
  exact .andI (ZT.eq_trans e.andE₁ (ZT.eq_symm (ZT.eq_trans d.andE₁ (z (slices W).re))))
    (ZT.eq_trans e.andE₂ (ZT.eq_symm (ZT.eq_trans d.andE₂ (z (slices W).im))))

#print axioms input_weight
#print axioms column_dot
#print axioms input_linear

end LeanProofs.IPRA.Analysis.CyclotomicFrame
