import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratorRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedMass

/-! # Determinants from a single pair of cut generators

The two coarse operators and marks are read once from the mean
coordinates. All remaining row tests are on explicit products of
the original cut matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCyclicAction (projectedTrace subst_projectedTrace sameProjectedTraces restricted
  determinants_of_projected_traces)
open RationalDivision (rationalEq_of_eq)
open RationalEqualizerTrace
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a U V : PTm 2}
  {q p d f w H J r s x y Z B c G₁ K₁ T₁ S₁ e₁ G₂ K₂ T₂ S₂ e₂ δ i k : PTm n}
  {A P L W u D Q M R v : PTm n}

theorem trace_of_generatorRows
    (left : Γ ⊢[PRAAx] generatorCut G₁ K₁ T₁ S₁ e₁ c δ r)
    (right : Γ ⊢[PRAAx] generatorCut G₂ K₂ T₂ S₂ e₂ c δ s)
    (mh : Γ ⊢[PRAAx] generatorMark G₁ K₁ T₁ H r) (mj : Γ ⊢[PRAAx] generatorMark G₂ K₂ T₂ J s)
    (data : Γ ⊢[PRAAx] slotComparison a U V q p d f w H J r s x y Z B)
    (l : Γ ⊢[PRAAx] meanRestriction K₁ e₁ H r A P W L u)
    (t : Γ ⊢[PRAAx] meanRestriction K₂ e₂ J s D Q M R v)
    (rows : Γ ⊢[PRAAx] generatorRows U V q p d f Z G₁ K₁ T₁ G₂ K₂ T₂ r s x y k)
    (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] projectedTrace A P u i ≐ projectedTrace D Q v i := by
  have h := generatorCut_mean left mh
  have j := generatorCut_mean right mj
  exact ipra_chain [← projectedTrace_of_mean i h.andE₁ h.andE₂.andE₁ l,
    mean_trace_of_generatorRowsAt left right mh mj data (generatorRows_at rows hi),
    projectedTrace_of_mean i j.andE₁ j.andE₂.andE₁ t]

theorem restricted_determinants_of_generatorRows {C E W' L' M' R' k' : PTm n}
    (left : Γ ⊢[PRAAx] generatorCut G₁ K₁ T₁ S₁ e₁ c δ r)
    (right : Γ ⊢[PRAAx] generatorCut G₂ K₂ T₂ S₂ e₂ c δ s)
    (mh : Γ ⊢[PRAAx] generatorMark G₁ K₁ T₁ H r) (mj : Γ ⊢[PRAAx] generatorMark G₂ K₂ T₂ J s)
    (data : Γ ⊢[PRAAx] slotComparison a U V q p d f w H J r s x y Z B)
    (l : Γ ⊢[PRAAx] meanRestriction K₁ e₁ H r A P W L u)
    (t : Γ ⊢[PRAAx] meanRestriction K₂ e₂ J s D Q M R v)
    (u' : Γ ⊢[PRAAx] restricted A P W' L' C u k)
    (v' : Γ ⊢[PRAAx] restricted D Q M' R' E v k')
    (rows : Γ ⊢[PRAAx] generatorRows U V q p d f Z G₁ K₁ T₁ G₂ K₂ T₂ r s x y k) :
    Γ ⊢[PRAAx] k ≐ k' ⋏ rationalEq (determinant C k) (determinant E k') := by
  refine determinants_of_projected_traces u' v'
    (trace_of_generatorRows left right mh mj data l t rows (zero_le _)) ?_
  unfold sameProjectedTraces
  ipra_enter [hi] with [left,right,mh,mj,data,l,t,rows] using [subst_generatorCut,
    subst_generatorMark,subst_slotComparison,subst_meanRestriction,subst_generatorRows,
    subst_rationalEq,subst_projectedTrace]
  exact rationalEq_of_eq (trace_of_generatorRows left right mh mj data l t rows hi)

#print axioms trace_of_generatorRows
#print axioms restricted_determinants_of_generatorRows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
