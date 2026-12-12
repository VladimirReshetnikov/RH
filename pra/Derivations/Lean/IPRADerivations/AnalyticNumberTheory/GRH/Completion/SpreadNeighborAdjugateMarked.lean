import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjugateMultiple
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDeterminantDescent

/-! Compute the source certificate directly from its trace form
and a scalar quotient of the common discriminant. There is no
additional matrix or matrix identity in the marked tests. -/

set_option autoImplicit false
set_option maxHeartbeats 75000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborAtlas (owner live)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices chart)
open SpreadNeighborIntegral (integral integer)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborTraceProducts (agrees)
open GaussianRationalHorner (qmul)
open GaussianScalarDeterminant (scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjugateData (M : PTm 1) (S L : PTm 2) : PTm 2 :=
  SpreadNeighborAdjugate.cleared S (inst1 M (var 1)) L

theorem adjugate_at (M : PTm 1) (S L : PTm 2) (j y : PTm n) :
    inst2 (adjugateData M S L) j y =
      SpreadNeighborAdjugate.cleared (inst2 S j y) (inst1 M y) (inst2 L j y) := by
  simp only [adjugateData,inst2,SpreadNeighborAdjugate.subst_cleared,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

def adjTests (T : Tables) (W : Matrices) (S L : PTm 2) (Δ p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let t := pairT (SpreadNeighborAtlas.owner d) y
  let X := inst2 W.map d y
  let s := inst2 S (SpreadNeighborAtlas.owner d) y
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    SpreadNeighborCramerClearing.magnitude X N (pw p N) ⋏
    scaled (inst2 T.forms zero (pairT zero t)) s (signed (p*p) zero) N ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    integral s N ⋏ qmul (SpreadNeighborAdjugate.factor (inst2 L (SpreadNeighborAtlas.owner d) y)) (scalarDet s N) ≐ signed Δ zero

theorem adjugate_dual_at (M : PTm 1) (S L : PTm 2) (j y Δ : PTm n)
    (h : Γ ⊢[PRAAx] integral (inst2 S j y) (inst1 M y))
    (a : Γ ⊢[PRAAx] qmul (SpreadNeighborAdjugate.factor (inst2 L j y)) (scalarDet (inst2 S j y) (inst1 M y)) ≐ signed Δ zero) :
    Γ ⊢[PRAAx] SpreadNeighborDiscriminantDual.dual
      (inst2 (adjugateData M S L) j y) (inst2 S j y) Δ (inst1 M y) := by
  rw [adjugate_at]
  exact SpreadNeighborAdjugate.multiple h a

theorem det_of_adj_tests (T : Tables) (W : Matrices) (M : PTm 1) (S L : PTm 2)
    (Δ p i f d y : PTm n)
    (v : Γ ⊢[PRAAx] adjTests T W S L Δ p i f (inst1 M y) d y) :
    Γ ⊢[PRAAx] detTests T W S (adjugateData M S L) Δ p i f (inst1 M y) d y := by
  ipra_obtain ⟨hx,cols,g,s,u,h,a⟩ := v
  refine .andI hx (.andI cols (.andI g (.andI s (.andI u ?_))))
  exact adjugate_dual_at M S L (SpreadNeighborAtlas.owner d) y Δ h a

#print axioms det_of_adj_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
