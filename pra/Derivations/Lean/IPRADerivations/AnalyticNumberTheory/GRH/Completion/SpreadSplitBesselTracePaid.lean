import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTraceCost

/-! Use the remaining 32d for the error in the original Gram
comparison. The resulting cost is 96d + 32d per level. A
comparison of Gram entries suffices to identify the columns. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient Level)
open SpreadClassPairing (character hermitian_star model_trace)
open SpreadGramError (approximation sub_congr centered centered_at subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint natural_point_add subst_naturalPoint)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_congr subst_positive)
open SpreadMatrixCompression (energy subst_energy)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixTrace (same subst_same chain post pre star read)
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadOrthogonalProjector (subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paid (X B M d : PTm n) := approximation X B M d (num 96) (num 16)

ipra_subst paid [SpreadGramError.subst_approximation]

theorem trace_paid (L : Level n) (U : PTm 2) (G P z b d M X : PTm n)
    (h : Γ ⊢[PRAAx] L.tests b d) :
    let B := principal U G (coefficient b) P z d
    (Γ ⊢[PRAAx] traceCost B (L.principal b d) d) →
    (Γ ⊢[PRAAx] before U G (coefficient b) P z d M X) →
    (Γ ⊢[PRAAx] paid X B M d) := by
  intro B e small
  refine .andI (by ipra_le!) (.andI (hermitian_star _ _ _) (.andI (trace_cost _ _ _ _ h e) ?_))
  have eq : Γ ⊢[PRAAx] (num 16+num 16 : PTm n) ≐ num 32 := by ipra_ring
  ipra_rw [eq] using [subst_positive,subst_qsub,subst_energy,subst_centered]
  exact small

theorem paid_on (X Y B M N d : PTm n) (h : Γ ⊢[PRAAx] paid X B M d)
    (e : Γ ⊢[PRAAx] same (gram X M d) (gram Y N d) d d) :
    Γ ⊢[PRAAx] paid Y B N d := by
  dsimp only [paid,approximation] at h
  ipra_rcases h as ⟨k,s,t,p⟩
  refine .andI k (.andI s (.andI t (positive_congr (sub_congr (.eqRefl _) ?_) p)))
  have c : Γ ⊢[PRAAx] same (centered (gram X M d) B d (num 16+num 16))
      (centered (gram Y N d) B d (num 16+num 16)) d d := by
    unfold same SpreadMatrixTrace.row
    ipra_enter [hi,hj] with [e] using [subst_same,subst_centered,subst_gram,subst_cell]
    refine (centered_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (centered_at _ _ _ _ _ _ hi hj).eqSymm)
    ipra_rw [read e hi hj] using [SpreadGramError.subst_quotient]
  exact SpreadMatrixTrace.trace_eq (chain (post _ _ (star c)) (pre _ _ c))

#print axioms trace_paid
#print axioms paid_on

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
