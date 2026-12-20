import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorTransport

/-! If a scalar clears both the source basis and the imaginary
coefficient of a two-trace isometry, the target prime divides that
scalar times the denominator of the source inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap transport_finish transport_start subst_clearMap)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}

open SpreadCodedTraceFamily (unrealify1 unrealify0_canonical)

def imag (s e p k q l X c : PTm n) :=
  unrealify1 (clearMap (between s e p k q l X) c (width s e)) (halfRank s e)

ipra_subst imag [SpreadCodedTraceFamily.subst_unrealify1,subst_clearMap,subst_between,subst_width,subst_halfRank]

theorem clear_transport (s e p k c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (h : Γ ⊢[PRAAx] maps s e p k q l X)
    (a : Γ ⊢[PRAAx] integerCells (clearMap (outbound s e p k) c (width s e)) (width s e))
    (b : Γ ⊢[PRAAx] integerCells (imag s e p k q l X c) (halfRank s e)) :
    Γ ⊢[PRAAx] integerCells (clearMap (between s e p k q l X) c (width s e)) (width s e) := by
  let N := width s e
  let M := between s e p k q l X
  have d := cleared_real s e c (rightMap_canonical _ _ _ _ _)
    (between_first s e p k hq hl h.andE₂.andE₁) (between_second s e p k hq hl h.andE₂.andE₂)
  have y := transport_finish a h.andE₁ (inverse_transition s e hq hl).andE₂
  exact integral_of_imag s e hq hl (unrealify0_canonical (matScale_canonical _ M N N)) b d y

theorem forced (s e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (pos : Γ ⊢[PRAAx] lt zero l) (h : Γ ⊢[PRAAx] isometry s e p k q l X Y)
    (g : Γ ⊢[PRAAx] integerCells (clearMap (inbound s e p k) a (width s e)) (width s e))
    (f : Γ ⊢[PRAAx] integerCells (clearMap (outbound s e p k) c (width s e)) (width s e))
    (b : Γ ⊢[PRAAx] integerCells (imag s e p k q l X c) (halfRank s e)) :
    Γ ⊢[PRAAx] dvd q (a*c) := by
  have t := clear_transport s e p k c hq hl h.andE₁ f b
  exact inbound_dvd s e hq hl pos (transport_start (inverse_transition s e hp hk).andE₂
    h.andE₂.andE₂.andE₂ (rightMap_canonical _ _ _ _ _) h.andE₂.andE₁.andE₁ g t)

#print axioms clear_transport
#print axioms forced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
