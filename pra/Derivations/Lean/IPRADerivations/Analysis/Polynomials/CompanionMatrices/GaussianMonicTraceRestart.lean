import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceDerivative

/-! # Reading the trace after any number of companion steps

Write H for the reduced product X^s G in the monic quotient.
Computing the matrix for XH from H or from the original input
gives the same diagonal, including its last entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra


open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values values_congr)
open GaussianPolynomialMultiplicationMatrix (slot slot_range stageF)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianMonicCompanionAction (multiplication_matrix_cell)
open GaussianRationalMatrixTrace (trace)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicScalarNorm (embeddedMatrix subst_embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows matrix_specialization_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbitRows (F G m s : PTm n) :=
  RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage F G m zero zero s

def value (F G m j r : PTm n) :=
  let A := coefficientRows F m
  let B := coefficientRows G m
  entry (values (GaussianPolynomialMultiplicationMatrix.stage A B m zero zero j) m (embed scalarZero)) r

ipra_subst orbitRows

theorem restart (F G m s j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] value F (orbitRows F G m s) m j r ≐ value F G m (s+j) r := by
  have h := stage_pair F G m s hm hF hG
  exact (embedded_stage F _ _ m r j hm h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hr).eqTrans
    (stage_shift _ _ m _ s j r hm (embedded_row_shape F m zero) (embedded_row_shape G m zero) hr)

theorem restarted_diagonal (F G m s j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F (orbitRows F G m (succ s)) m) j j ≐
      cell (shifted F (orbitRows F G m s) m) j j := by
  have h := (stage_pair F G m s hm hF hG).andE₁
  have k := (stage_pair F G m (succ s) hm hF hG).andE₁
  have hr := slot_range m j hj
  have left := matrix_specialization_at F _ m j j (.andI hm (.andI hF k)) hj hj
  have right := rational_shift_diagonal F _ m j hm hF h hj
  have index : Γ ⊢[PRAAx] succ s+j ≐ s+succ j := by ipra_ring
  refine left.eqTrans ((multiplication_matrix_cell _ _ _ _ _ _ j j hj hj).eqTrans ?_)
  refine (restart F G m (succ s) j _ hm hF hG hr).eqTrans ?_
  refine .eqTrans ?_ (right.eqTrans (restart F G m s (succ j) _ hm hF hG hr)).eqSymm
  exact entry_congr (values_congr (congrAp2 stageF index (.eqRefl _)) (.eqRefl _) (.eqRefl _))
    (.eqRefl _)

theorem orbit_trace (F G m s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] trace (embeddedMatrix F (orbitRows F G m (succ s)) m) m ≐
      leading (derivativeProduct F (orbitRows F G m s) m) m := by
  have h := (stage_pair F G m s hm hF hG).andE₁
  refine .eqTrans ?_ (trace_derivative F _ m hm len hF h)
  ipra_qsum_congr [hj] with [hm,hF,hG] using
    [trace,subst_embeddedMatrix,subst_orbitRows,subst_shifted,subst_rowShape]
  ipra_scope j sh Δ
  exact restarted_diagonal (sh F) (sh G) (sh m) (sh s) j hm hF hG hj

#print axioms restart
#print axioms restarted_diagonal
#print axioms orbit_trace

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
