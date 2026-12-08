import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceQuadrature

/-!
# The argument floor of the actual dyadic Laplace quadrature

The finite pole pilot (`FinitePolePilotTail`, `FinitePolePilotDisk`) is stated for arbitrary
weight and argument programs `PTm 2` in the variables `(node, datum)`. The programs
`weightBody g` and `argumentBody g` of `PrimeRemainderDyadicLaplaceQuadrature` have exactly this
shape (`var 0` is the node index, `var 1` the datum), so they are used without any re-indexing.

The Taylor argument of the node `i` of the actual quadrature is

  `a_i = (u/v) · G(n_i) / H!`,   `G(n) = S(n·m, H!) ∸ S(b·m, H!)`,

where `u/v` is the shift, `b = 2^gridClock` the dyadic denominator, `n_i = b + offset + i` the
node numerator, `m` the mesh factor, `H` the harmonic horizon and `S(N, F) = ∑_{j<N} ⌊F/(j+1)⌋`.
The pilot asks for a floor `A ≤ a_{M+i}` for every `i < K` (`argumentFloor`). Since `S` is
monotone in its cutoff, this module reduces the floor for all far nodes to one integer
inequality at the first far node `M`:

  `A · (v · H!) ≤ u · G(n_M)`                                              (`farNode g M x A`).

* `node_floor`: `farNode g M x A` gives `A ≤ a_{M+i}` for every term `i`;
* `argument_floor`: `farNode g M x A` gives `argumentFloor (argumentBody g) M K x A` for every `K`;
* `near_prefix`: the near rows of a window give the near rows of every shorter window.

Not proved here: `farNode` itself, a single quantifier-free inequality between explicit terms.
`ActualLaplaceFarNode.far_node_of_doublings` derives it from three order relations between the
window, the horizon and the shift. The hypothesis `sourceReady g x` is used only for `1 ≤ v`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplaceFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply subst_radiusPoint)
open GaussianRationalHorner (positive_product)
open FinitePolePilotDecay (radius_order)
open FinitePolePilotTail (argumentFloor)
open PrimeRemainderDyadicCutoffBound (meshFactor)
open PrimeRemainderDyadicLaplaceQuadrature
  (Grid argument argumentBody argument_body_at meshScale nearRows nodeDen nodeNum sourceReady subst_sourceReady)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open RationalArgmin (rationalLE rationalLE_congr)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The Taylor argument of the node `M` is at least `A`, with all denominators cleared:
`A · (shiftDenominator · H!) ≤ shiftNumerator · (S(n_M · m, H!) ∸ S(b · m, H!))`. -/
def farNode (g : Grid) (M x A : PTm n) : Fm PTm n :=
  le (A*(scalarAt g.shiftDenominator x*fact (scalarAt g.source.horizon x)))
    (scalarAt g.shiftNumerator x*
      fractionalLog (nodeNum g M x) (nodeDen g x) (meshScale g x) (fact (scalarAt g.source.horizon x)))
ipra_subst farNode [nodeNum,nodeDen,meshScale,subst_scalarAt,fractionalLog,meshFactor]

/-- The floor at the node `M` holds at every later node `M + i`. -/
theorem node_floor (g : Grid) (M i x A : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (far : Γ ⊢[PRAAx] farNode g M x A) :
    Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint A one)) (fstT (argument g (M+i) x)) := by
  let u := scalarAt g.shiftNumerator x
  let v := scalarAt g.shiftDenominator x
  let b := nodeDen g x
  let m := meshScale g x
  let F := fact (scalarAt g.source.horizon x)
  let G := fractionalLog (nodeNum g M x) b m F
  let G' := fractionalLog (nodeNum g (M+i) x) b m F
  have hv : Γ ⊢[PRAAx] le one v := hs.andE₂.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have node : Γ ⊢[PRAAx] le (nodeNum g M x) (nodeNum g (M+i) x) :=
    add_le_add_left _ (add_le_add_left _ (le_add_right M i))
  have sums : Γ ⊢[PRAAx] le (S (nodeNum g M x*m) F) (S (nodeNum g (M+i) x*m) F) :=
    S_mono F (mul_le_mul_right m node)
  have mono : Γ ⊢[PRAAx] le G G' :=
    Order.monus_le_of_le_add (le_trans sums (Common.le_add_monus _ _))
  have far' : Γ ⊢[PRAAx] le (A*(v*F)) (u*G) := far
  have cleared : Γ ⊢[PRAAx] le (v*F*A) (u*G'*one) :=
    le_congr (mul_comm _ _) (Common.mul_one_right _).eqSymm (le_trans far' (mul_le_mul_left u mono))
  have value : Γ ⊢[PRAAx] argument g (M+i) x ≐ radiusPoint (u*G') (v*F) := radius_multiply u v G' F hv hF
  exact rationalLE_congr (.eqRefl _) (congrFst value).eqSymm
    (radius_order A one (u*G') (v*F) (le_refl one) (positive_product _ _ hv hF) cleared)

/-- The floor of the Taylor arguments of all far nodes, from the single inequality at the node
`M`. -/
theorem argument_floor (g : Grid) (M K x A : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (far : Γ ⊢[PRAAx] farNode g M x A) : Γ ⊢[PRAAx] argumentFloor (argumentBody g) M K x A := by
  unfold argumentFloor
  ipra_enter [hi] with [hs,far] using [subst_sourceReady,subst_farNode,subst_radiusPoint]
  rw [argument_body_at]
  exact node_floor g _ (var 0) _ _ hs far

/-- The near rows of the window `N` contain the near rows of every shorter window. -/
theorem near_prefix (g : Grid) (M N x : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] nearRows g N x) : Γ ⊢[PRAAx] nearRows g M x := by
  unfold nearRows
  ipra_enter [hin] with [leN := hMN] using [subst_le]
  exact h.allOpen.wk.impE (lt_of_lt_of_le Prf.hyp0 leN)

#print axioms argument_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplaceFloor
