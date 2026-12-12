import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTiles

/-! To compare the stored pullback with every trace equation
it suffices to check a single change of basis on the coefficient
tuple. The same basis works for all linear observations. -/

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

open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborRepeatedTrace (tiles subst_tiles)
open SpreadNeighborObservation (lifted)
open SpreadNeighborObservation.Basis (matrixProgram)

def realizes (T V : PTm 2) (X m d f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    same (pull (tiles (trace T (var 0) (Syn.shift z)) (Syn.shift m) (Syn.shift d)) (Syn.shift X)
      (Syn.shift d)) (trace V (var 0) (Syn.shift z)) (Syn.shift d) (Syn.shift d))

ipra_subst realizes [subst_pull,subst_tiles,subst_same,subst_trace,Syn.shift_subst,Syn.subst_shift]

theorem realizes_at {T V : PTm 2} {X m d f z ℓ : PTm n}
    (h : Γ ⊢[PRAAx] realizes T V X m d f z) (hℓ : Γ ⊢[PRAAx] lt ℓ f) :
    Γ ⊢[PRAAx] same (pull (tiles (trace T ℓ z) m d) X d) (trace V ℓ z) d d := by
  ipra_elim h at ℓ with [hℓ] using [subst_same,subst_pull,subst_tiles,subst_trace]

theorem commute (T V : PTm 2) (W : PTm 1) (O X m d f j z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] observes (actual (family T)) (weights W) O m f (pairT j z))
    (h : Γ ⊢[PRAAx] realizes T V X m d f z) :
    Γ ⊢[PRAAx] same (pull (tiles O m d) X d) (rowMatrix V W j d f z) d d := by
  have p := pulled _ _ _ X _ _ _ (on_tiles _ _ _ _ d _ _ hm e)
  have c := compiled (Γ := Γ) (family V) (weights W) d f (pairT j z)
  unfold rowMatrix
  ipra_enter [hi,hk] with [p,c,h] using
    [subst_matrix,subst_cell,subst_pull,subst_tiles,subst_inputs,subst_grid,subst_observes,subst_realizes]
  refine (read p hi hk).eqTrans (Prf.eqTrans ?_ (read c hi hk).eqSymm)
  unfold combination
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hℓ] with [hi,hk,h] using [subst_pos,subst_grid,subst_inputs,subst_realizes]
  refine (pulled_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (body_at _ _ _ _ _ _).eqSymm)
  refine qmul_congr (SpreadNeighborObservation.lifted_at _ _ _ _ _) ?_
  ipra_rw [tiled_at,family_at T,family_at V] using [subst_cell,subst_pull,subst_tiles]
  exact SpreadMatrixTrace.read (realizes_at h hℓ) hi hk

#print axioms commute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
