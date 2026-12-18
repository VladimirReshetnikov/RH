import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectionClearing
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePairings

/-! # Local operators and the two projection tests

The two test pairings supply nonvanishing as well as the estimate for
the residual factor. On the same input columns, a single operator on
the target of the projection bounds its finite charge. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalLocalClearing (projectedTarget cost_of_target cost_of_retraction cost_of_gram)
open RationalLocalLattice (width_le)
open RationalMatrixAlgebra
open RationalPrimeValuation (value nonzero value_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : Projection n} {p S c e u d g D C W : PTm n}

def setup (A : Projection n) (p : PTm n) :=
  nonzero A.gram ⋏ fullColumns A.F A.b A.d ⋏
    matEq (matMul A.F A.B A.b A.d A.k) A.Y A.b A.k ⋏ A.inputs p

theorem geometry_of_pair (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] A.setup p) (pairs : Γ ⊢[PRAAx] A.pairTests p S c e u d g) :
    Γ ⊢[PRAAx] A.geometry p := by
  have prod := value_multiply _ _ _ hp pairs.andE₂.andE₁.andE₂.andE₁
    pairs.andE₂.andE₂.andE₂.andE₁
  exact .andI src.andE₁ (.andI prod.andE₁ src.andE₂)

def clearsAt (A : Projection n) (p limit C W : PTm n) :=
  let P := projectedTarget p A.H A.V A.F A.b A.k A.d
  nonzero (determinant C A.k) ⋏
    integralRect p (matMul C P A.k A.k A.d) A.k A.d ⋏
    zle (value p (determinant C A.k)) (ZT.ofNat limit) ⋏
    (integralRect p C A.k A.k ⋎ matEq (matMul A.F W A.b A.d A.k) A.V A.b A.k)

def clears (A : Projection n) (p D C W : PTm n) :=
  A.clearsAt p (val p D) C W

theorem clears_of_limit {L : PTm n}
    (op : Γ ⊢[PRAAx] A.clearsAt p L C W) (eq : Γ ⊢[PRAAx] val p D ≐ L) :
    Γ ⊢[PRAAx] A.clears p D C W := by
  unfold clearsAt at op
  ipra_rcases op as ⟨nz,clear,paid,choice⟩
  refine .andI nz (.andI clear (.andI ?_ choice))
  exact PolynomialBisection.zle_congr rfl (by rw [ZT.toZ_ofNat,ZT.toZ_ofNat,natEq eq]) paid

theorem checks_of_operator (hp : Γ ⊢[PRAAx] prime p)
    (geo : Γ ⊢[PRAAx] A.geometry p) (op : Γ ⊢[PRAAx] A.clears p D C W) :
    Γ ⊢[PRAAx] A.checks p D := by
  refine checks_of_cost hp geo ?_
  dsimp only [clears,clearsAt] at op
  ipra_rcases op as ⟨nz,clear,paid,choice⟩
  have gram := geo.andE₁
  have wid := width_le geo.andE₂.andE₂.andE₁
  ipra_cases choice as [int,incl] with [hp,gram,wid,nz,clear,paid]
  · exact cost_of_target hp gram int nz clear paid
  · exact cost_of_retraction hp gram wid incl nz clear paid

theorem checks_of_gram (hp : Γ ⊢[PRAAx] prime p)
    (geo : Γ ⊢[PRAAx] A.geometry p)
    (int : Γ ⊢[PRAAx] integralRect p A.V A.b A.k)
    (dual : Γ ⊢[PRAAx] integralRect p (matMul (transpose A.V A.b A.k) A.H A.k A.b A.b) A.k A.b)
    (price : Γ ⊢[PRAAx] zle (value p A.gram) (ZT.ofNat (val p D))) :
    Γ ⊢[PRAAx] A.checks p D := by
  have low := cost_of_gram hp geo.andE₁ A.F (width_le geo.andE₂.andE₂.andE₁) int dual
  exact checks_of_cost hp geo (le_congr (add_zero _) (add_zero _)
    (PolynomialBisection.zle_trans low price))

#print axioms geometry_of_pair
#print axioms clears_of_limit
#print axioms checks_of_operator
#print axioms checks_of_gram

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
