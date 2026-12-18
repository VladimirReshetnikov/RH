import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSourceCode
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAmbientMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCoordinateSource

/-! # Estimate the original input before clearing or selecting the projection

The stronger ambient second moment test uses only the Gaussian width
and the size of the group. Transfer all three tests through a change
of input scale using exact equality of the normalized tables. The
determinant test still refers to the actual selected columns. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalProjectedEnergy.Regular (Span ambientBound ambient_congr)
open TerminalJoinNearBound (base)

variable (u : GaussianWitness) (r : Request)

theorem cleared_code {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] ((u.cleared r).generated r).W ≐ (u.generated r).W :=
  Span.normalized_compensate u.data.projection.scale u.W
    (querySpan r u.data.projection.span).N u.s (u.clearing_nonzero r)

def inputMoments :=
  let e := querySpan r u.data.projection.span
  let W := Span.normalizedSource u.data.projection.scale u.W e.N u.s
  let T := identityModels u.reference u.models
  let t := identityArgs r u.data u.clock u.s u.args
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  translationLevel r u.data W u.s T t true ⋏
    translationLevel r u.data W u.s T t false ⋏ ambientBound W e.N u.s b e.args

def preparedInput := (u.cleared r).coordinateInput r (u.cleared r).s

def projectedInput := projected r (((u.preparedInput r).generated r).weighted.model r)

theorem cleared_moments (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.inputMoments r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.cleared r).coordinateMoments r := by
  let g := u.projectedInput r
  dsimp only [inputMoments] at h
  ipra_rcases h as ⟨left,right,moment⟩
  have eq := (u.cleared_code (Γ := [r.supplyGuard r.tailOrder]) r).eqSymm
  have fields := query_fields r u.data hN
  have test := g.projection.span.gaussian_of_ambient g.projection.maps.projector
    fields.andE₁.andE₁ fields.andE₂.andE₁ (.eqRefl two) (ambient_congr eq moment)
  exact .andI (translation_congr r u.data _ u.s _ _ true eq left)
    (.andI (translation_congr r u.data _ u.s _ _ false eq right) test)

theorem inputs_of_ambient (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.inputMoments r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.preparedInput r).globalInputs r :=
  (u.cleared r).inputs_of_coordinates r hN (u.cleared_moments r hN h)

theorem prepared_raw
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r)
    (power : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.frame.power) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.preparedInput r).rawSource r := by
  have eq : (u.preparedInput r).rawSource r = (u.cleared r).rawSource r := by
    simp only [raw_formula,preparedInput,coordinateInput,inputShape]
  rw [eq]
  exact u.raw_of_shape r h power

#print axioms cleared_code
#print axioms cleared_moments
#print axioms inputs_of_ambient
#print axioms prepared_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
