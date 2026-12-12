import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassGenerated

/-! The norm of the distinguished vector has only its unit
coefficient. Hence every reference target is already the
corresponding entry of the first trace column. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborObservation
open SpreadNeighborObservation.Basis (traces functional traceMatrix subst_traceMatrix traceTargets)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalFiberVandermonde (delta)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)

def normalized (T : PTm 2) (f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    cell (trace T (var 0) (Syn.shift z)) zero zero ≐ delta zero (var 0))

ipra_subst normalized [subst_trace,subst_cell,Syn.subst_shift,Syn.shift_subst,
  GaussianRationalFiberVandermonde.subst_delta]

theorem at_unit (T : PTm 2) (W : PTm 1) (O m f j z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] normalized T f z)
    (e : Γ ⊢[PRAAx] observes (actual (family T)) (weights W) O m f (pairT j z)) :
    Γ ⊢[PRAAx] cell O zero zero ≐ recode (cell (inst1 W z) j zero) := by
  refine (read e hm hm).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta (weights W) f zero (pairT j z) hf).eqTrans (recode_congr (weights_at _ _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody (weights W)) f _
    (pairT zero (pairT j z)) ?_
  ipra_enter [hℓ] using [subst_pos]
  have v := h.allOpen.wk.impE hℓ
  simp only [Syn.shift] at v
  refine (body_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm)
  ipra_rw [family_at T] using [subst_cell,subst_qmul]
  exact (qmul_congr (.eqRefl _) v).eqTrans (qmul_commutative _ _)

theorem model_of_unit (A : Program) (Z : Family) (T : PTm 2) (B : Structure) (j t i x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (Z.width x)) :
    let z := pairT t (pairT i x)
    let f := inst1 (degree A) z
    (Γ ⊢[PRAAx] lt j f) →
    (Γ ⊢[PRAAx] normalized T f z) →
    (Γ ⊢[PRAAx] observes (actual (family T)) (weights (pairing A B)) (inst2 Z.reference j x)
      (Z.width x) f (pairT j z)) →
    (Γ ⊢[PRAAx] model A Z T B j t i x) := by
  intro z f hj h e
  have hf := le_trans (Common.one_le_succ _) hj
  refine .andI e (Prf.eqSymm ?_)
  refine (at_unit T _ _ _ _ _ _ hm hf h e).eqTrans ?_
  unfold pairing
  rw [Basis.program_at]
  have v := Basis.cell_at (Γ := Γ) B (functional B (degree A)) f j zero z hj hf
  exact (recode_congr v).eqTrans ((recode_eq _ (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqTrans v.eqSymm)

#print axioms model_of_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
