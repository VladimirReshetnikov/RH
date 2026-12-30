import IPRADerivations.Foundations.DyadicSquareReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCyclicSourceFit

/-! # The square of the grid scale fits the source bound

The group order and grid denominator together use at most b bits per
place. The source degree contains x b boxes for each of these places.
This leaves all but at most one part in 6x of the exponent available
for the other factor in the determinant comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 42800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra


open LeanProofs.IPRA.Foundations.DyadicSize (square_reserve)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadColumnBasis (sourceBase sourceBound sourceDegree)
open TerminalRateCyclicSourceCap (source_fit)

def gridScale (u : GaussianWitness) (q : Request) :=
  (querySpan q u.data.projection.span).N * u.gridDivisor q

def gridReserve (q : Request) :=
  let x := cutoffCoordinate
  let z := TerminalGainCofinalSource.data q.movingInputs x (movingOrder q.tailOrder) zero zero
  let b := sourceBase z.rank z.placeCount (z.conductor*z.twist)
  let d := sourceDegree z.rank z.placeCount (x*z.base)
  pw b (monus (num 6*d) (z.base*z.placeCount))

private theorem reserve_fit {n : ℕ} {Γ : List (Fm PTm n)} {b f h x k c : PTm n}
    (hx : Γ ⊢[PRAAx] le one x) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one f) (hh : Γ ⊢[PRAAx] le one h)
    (cap : Γ ⊢[PRAAx] le c (pw two (b*f))) :
    let A := sourceBound k f h (x*b)
    let R := pw (sourceBase k f h) (monus (num 6*sourceDegree k f (x*b)) (b*f))
    Γ ⊢[PRAAx] le one R ⋏ le (c*c*R) A ⋏ le (pw A (pred (num 6*x))) (pw R (num 6*x)) := by
  intro A R
  have width : Γ ⊢[PRAAx] le (two+two) (sourceBase k f h) := by
    have pos := pw_one_le (Common.one_le_mul _ _ hf hk) two
    unfold sourceBase
    ipra_le 2 + 6*sl hh + 𝔞 (num 6*h)*sl pos
  have room : Γ ⊢[PRAAx] le (num 6*x*(b*f)) (num 6*sourceDegree k f (x*b)) := by
    unfold sourceDegree
    ipra_le 𝔞 (num 6*k*f)
  exact square_reserve width cap (Common.one_le_mul (num 6) x (by ipra_le!) hx) room

theorem grid_reserve (u : GaussianWitness) (q : Request)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let R := gridReserve q
    let C := u.gridScale q
    let A := cosetAllowance q
    let n := num 6*cutoffCoordinate
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] le one R ⋏ le (C*C*R) A ⋏
      le (pw A (pred n)) (pw R n) := by
  intro R C A n
  have src := q.supply_sources q.tailOrder
  have guard : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have fit := source_fit q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) one zero
    src.andE₁ src.andE₂ (le_trans (le_add_right _ _) guard.andE₂.andE₂) (le_refl _)
  have grid := u.grid_scale_bounds q hN
  exact reserve_fit grid.andE₁ fit.andE₁ fit.andE₂.andE₁ fit.andE₂.andE₂.andE₁
    grid.andE₂.andE₂.andE₂

theorem grid_square (u : GaussianWitness) (q : Request)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let c := (querySpan q u.data.projection.span).N * u.gridDivisor q
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (c*c) (cosetAllowance q) := by
  intro c
  have h := u.grid_reserve q hN
  exact le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (c*c) h.andE₁)) h.andE₂.andE₁

#print axioms grid_reserve
#print axioms grid_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
