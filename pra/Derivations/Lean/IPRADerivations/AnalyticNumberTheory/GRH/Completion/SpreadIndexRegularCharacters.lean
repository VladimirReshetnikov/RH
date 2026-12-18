import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanPowerTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularProjection

/-! # Projected character tests on the two-factor regular model

The same moment hypotheses used for the orbit argument give the
idempotent and both commutations. Compute each test by compressing a
relative-position kernel, and restrict it to the product image. The
comparison of traces at the origins is a separate arithmetic input. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularProjection

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalEq)
open RationalCyclicAction (commute_mul restricted)
open RationalIndependentColumns (idempotent product_idempotent imageOperator coordinates
  restricted_idempotent)
open RationalMatrixAverages (characters)
open RationalOrthogonalBasis (absorbBasis)
open RationalProjectedEnergy (ProjectionData preserves preserves_product)
open RationalProjectedEnergy.Regular (Span)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {Γ : List (Fm PTm 1)} (a b : RegularProjection) (S : Inputs) (t : PTm 1)

theorem moment_projector (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (pair : Γ ⊢[PRAAx] a.moments S t) :
    let e := a.span
    Γ ⊢[PRAAx] idempotent a.maps.projector e.target ⋏
      preserves Span.actions a.maps.projector e.N e.target e.actionCode := by
  ipra_rcases a.span.laws hq hp as ⟨_,_,_,_,act⟩
  dsimp only [moments] at pair
  ipra_rcases pair as ⟨_,_,r₁,r₂,first,second,_⟩
  have e := ProjectionData.preserves_of_estimates hq hp act r₁.andE₁ first
  have f := ProjectionData.preserves_of_estimates hq hp act r₂.andE₁ second
  exact .andI (product_idempotent first.andE₁.andE₁ second.andE₁.andE₁
    (ProjectionData.commute_of_estimates e second)) (preserves_product e f)

def testOperator (H : PTm 2) (i x : PTm 1) :=
  inst2 (Span.operators H) i (a.span.operatorCode x)

def projectedTest (H : PTm 2) (i x : PTm 1) :=
  imageOperator a.span.metric a.maps.projector (a.testOperator H i x) a.span.target

theorem test_restricted (H : PTm 2) (i x : PTm 1)
    (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (pair : Γ ⊢[PRAAx] a.moments S t) :
    let e := a.span
    let P := a.maps.projector
    let J := absorbBasis e.metric zero P e.target zero e.target
    let L := coordinates e.metric P e.target e.target a.columns
    Γ ⊢[PRAAx] restricted (a.testOperator H i x) P J L (a.projectedTest H i x) e.target a.columns := by
  ipra_rcases a.span.laws hq hp as ⟨_,gs,gp,_,_⟩
  have idem := (a.moment_projector S t hq hp pair).andE₁
  have op := a.span.operator_preserves H i x hq hp
  dsimp only [moments] at pair
  ipra_rcases pair as ⟨_,_,_,_,first,second,_⟩
  exact restricted_idempotent gs gp idem (commute_mul
    (ProjectionData.commute_of_estimates op first) (ProjectionData.commute_of_estimates op second))

theorem projected_characters {H K : PTm 2} {M x y : PTm 1}
    (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (hq' : Γ ⊢[PRAAx] le two b.span.q) (hp' : Γ ⊢[PRAAx] le two b.span.p)
    (size : Γ ⊢[PRAAx] a.span.N ≐ b.span.N)
    (pair : Γ ⊢[PRAAx] a.moments S t) (pair' : Γ ⊢[PRAAx] b.moments S t)
    (same : Γ ⊢[PRAAx] a.span.matchingOrigins b.span H K M a.maps.projector b.maps.projector x y) :
    Γ ⊢[PRAAx] characters (Span.operators H) (Span.operators K) M a.maps.projector
      b.maps.projector a.span.target b.span.target (a.span.operatorCode x) (b.span.operatorCode y) :=
  a.span.characters_of_origins b.span hq hp hq' hp' size
    (a.moment_projector S t hq hp pair).andE₂ (b.moment_projector S t hq' hp' pair').andE₂ same

theorem projected_determinants (H K : PTm 2) (i j x y : PTm 1)
    (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (hq' : Γ ⊢[PRAAx] le two b.span.q) (hp' : Γ ⊢[PRAAx] le two b.span.p)
    (size : Γ ⊢[PRAAx] a.span.N ≐ b.span.N)
    (pair : Γ ⊢[PRAAx] a.moments S t) (pair' : Γ ⊢[PRAAx] b.moments S t)
    (constant : Γ ⊢[PRAAx] rationalEq (a.span.originTrace a.maps.projector)
      (b.span.originTrace b.maps.projector))
    (same : Γ ⊢[PRAAx] a.span.matchingPowers b.span (a.testOperator H i x) a.maps.projector
      (b.testOperator K j y) b.maps.projector a.columns) :
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest H i x) a.columns)
        (determinant (b.projectedTest K j y) b.columns) :=
  a.span.determinant_of_origins b.span hq hp hq' hp' size
    (a.span.operator_preserves H i x hq hp) (a.moment_projector S t hq hp pair).andE₂
    (b.span.operator_preserves K j y hq' hp') (b.moment_projector S t hq' hp' pair').andE₂
    (a.test_restricted S t H i x hq hp pair) (b.test_restricted S t K j y hq' hp' pair')
    constant same

#print axioms moment_projector
#print axioms test_restricted
#print axioms projected_characters
#print axioms projected_determinants

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularProjection
