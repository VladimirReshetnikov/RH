import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySeededSource

/-! # Match the rounded reference basis to the ordinary source

Seed the paired source with the multiplicity recovered from the trace.
The place count for the seeded source agrees with the query count
under the supply guard, even after changing the auxiliary parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalGainArchCofinal (level)

variable (u : GaussianWitness) (r : Request)

theorem withBasis_shape {Γ : List (Fm PTm 1)} (W s : PTm 1)
    (shape : Γ ⊢[PRAAx] u.sourceShape r) (width : Γ ⊢[PRAAx] s ≐ u.s) :
    Γ ⊢[PRAAx] (u.withBasis W s).sourceShape r := by
  rw [source_shape_formula] at shape ⊢
  have h := congrMul width (.eqRefl two)
  refine .andI shape.andE₁ (.andI (le_congr (.eqRefl _) h.eqSymm shape.andE₂.andE₁) ?_)
  have inp := shape.andE₂.andE₂
  dsimp only [inputShape] at inp ⊢
  ipra_rcases inp as ⟨cell,len,size,height,dim,rows,box⟩
  exact .andI cell (.andI len (.andI size (.andI height
    (.andI (h.eqTrans dim) (.andI rows box)))))

def cosetSource :=
  (u.seeded r (pred (u.selectedCopies r))).fromCosets r (u.selectedGroups r)

theorem coset_source (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let v := u.cosetSource r
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.sourceShape r ⋏ le one v.data.frame.power ⋏
      selectedAverageTests r v.data cosetTest (u.selectedData r) (v.generated r).W v.s := by
  intro v
  let B := u.selectedCopies r
  let y := u.seeded r (pred B)
  let S := r.movingInputs
  let j := movingOrder r.tailOrder
  have cut := u.query_cosets r hN
  have hf := period_places r r.tailOrder (succ u.data.M)
    (level S cutoffCoordinate j (fieldDiscriminant S))
  have width : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.s ≐ y.s :=
    cut.andE₂.andE₁.eqTrans
      (congrMul (congrAp2 powF hf (.eqRefl _)) (Common.pos_of_one_le cut.andE₁))
  exact .andI (y.withBasis_shape r v.W v.s (u.seeded_shape r (pred B)) width)
    (.andI (Common.one_le_succ u.data.frame.power) cut.andE₂.andE₂)

#print axioms withBasis_shape
#print axioms coset_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
