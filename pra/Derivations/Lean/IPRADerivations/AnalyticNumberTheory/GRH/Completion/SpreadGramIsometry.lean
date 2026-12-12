import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramBalance

/-! Reduce the near-isometry test over every full column frame to
two squared norm bounds. The frame itself no longer occurs in
the hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianPositiveRealArithmetic (positive subst_positive)
open SpreadOrthogonalProjector (projector subst_projector gram subst_gram)
open SpreadProjectionPairing (of_frame)
open SpreadMatrixTrace (dimension)
open SpreadMatrixCompression (energy subst_energy)
open SpreadAmbientPreimage (atRank isometry)
open SpreadRealTrace (lower subst_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bounds (G C D B M d A H h w : PTm n) :=
  (H ≐ h+h+w) ⋏ error C D d (A*H) h ⋏ split G (gram B M d) C d ⋏
    positive (qsub (naturalPoint (d*w)) (energy B M d))

ipra_subst bounds

theorem frame (G C D B M d A H h w F k : PTm n)
    (e : Γ ⊢[PRAAx] bounds G C D B M d A H h w)
    (hk : Γ ⊢[PRAAx] le k d)
    (hf : Γ ⊢[PRAAx] shape F d k ⋏ (rank F d k ≐ k)) :
    Γ ⊢[PRAAx] lower G (projector F d k) d k A H := by
  unfold bounds at e
  ipra_rcases e as ⟨total,defect,parts,bad⟩
  have orth := of_frame _ _ _ hf.andE₁ hf.andE₂
  have dim := dimension _ _ _ hf.andE₁ hf.andE₂
  have upper := discarded B _ M d orth
  have lo := full C D _ d k _ _ defect orth dim hk
  exact combine_losses _ _ _ _ _ _ _ _ _ _ total (split_trace _ _ _ _ _ parts) lo bad upper

theorem near (G C D B M d A H h w : PTm n)
    (e : Γ ⊢[PRAAx] bounds G C D B M d A H h w) :
    Γ ⊢[PRAAx] isometry G d A H := by
  unfold isometry
  ipra_enter [hk] with [e] using [subst_bounds]
  unfold atRank
  ipra_enter [hf] with [e,hk] using [subst_bounds]
  exact frame _ _ _ _ _ _ _ _ _ _ _ _ e hk hf

#print axioms near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
