import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceMassRow

/-!
# One row of positive weight makes the mass of a grid positive

`TwistGridObstruction.mass_row` reads one row of the mass of a grid `g` at the parameter `x`:
`(j+1)·c(j+1) = N!·w(j+1)` for `j < N`, `N` the source cutoff and `w = rowWeight` the coefficient without
its factorial quotient. Hence a single row `r ≤ N` with `w(r) ≥ 1` gives `mass g x ≥ N! ≥ 1`. With the row
`r = d^{φ(q)}` of `SourceMassRow` this gives positivity of the mass for every grid whose source has
twist `d` (a prime), modulus `q ≥ 1` prime to `d`, mesh `M ≥ 1`, horizon `Hz ≥ M + 1`, and cutoff
`N ≥ d^{φ(q)}`.

* `row_weight_at`: `w(r) = twistedResidue(d, q, r)·Λ_w(r)` read at the source fields (`d`, `q`, `M`,
  `Hz` the fields of the source evaluated at `x`), a syntactic identity.
* `mass_of_row`: `1 ≤ r ≤ N` and `1 ≤ w(r)` give `1 ≤ mass g x`.
* `mass_positive_grid`: `1 ≤ mass g x` for a grid whose source fields at `x` are `d`, `q`, `M`, `Hz`
  as above and whose cutoff at `x` is at least `d^{φ(q)}`.

Not proved here (explicit hypotheses of `mass_positive_grid`): the conditions on the source fields,
`1 ≤ q`, `d` prime, `gcd(q, d) = 1`, `1 ≤ M`, `M + 1 ≤ Hz`, and the cutoff bound `d^{φ(q)} ≤ N`. For the
concrete schedules the field conditions hold and the cutoff bound is reduced to a bound on the
precision in `SourceMassPositive`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceMassGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderMellinPrimePrimitive (massBody mass)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TwistGridObstruction (rowWeight mass_row)
open SourceMassRow (row_weight_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row weight at `r`, read at the source fields. -/
theorem row_weight_at (s : SmoothingData) (r x : PTm n) :
    inst2 (rowWeight s) r x = twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) r*
      Lam wt r (pairT (scalarAt s.mesh x) (fact (scalarAt s.horizon x))) := by
  simp [rowWeight, inst2, subst_scalarAt]

/-- **One row of weight at least one makes the mass at least one.** -/
theorem mass_of_row (g : Grid) (r x : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hrN : Γ ⊢[PRAAx] le r (scalarAt g.source.cutoff x))
    (hw : Γ ⊢[PRAAx] le one (inst2 (rowWeight g.source) r x)) :
    Γ ⊢[PRAAx] le one (mass g x) := by
  have hp : Γ ⊢[PRAAx] r ≐ succ (pred r) := Common.pos_of_one_le hr
  have hj : Γ ⊢[PRAAx] lt (pred r) (scalarAt g.source.cutoff x) := le_congr hp (.eqRefl _) hrN
  have row := mass_row g (pred r) x hj
  rw [inst2_shiftBody] at row
  have term := LeanProofs.IPRA.term_le_sum (massBody g) (x := x) hj
  have hw' : Γ ⊢[PRAAx] le one (inst2 (rowWeight g.source) (succ (pred r)) x) :=
    le_congr (.eqRefl _) (congrInst2 _ hp (.eqRefl x)) hw
  exact le_trans (Common.one_le_mul _ _ (GammaEulerMesh.factorial_positive _) hw') (le_congr row (.eqRefl _) term)

/-- **The mass of a twisted grid is positive** once its cutoff reaches `d^{φ(q)}`. -/
theorem mass_positive_grid (g : Grid) (x q d M Hz : PTm n)
    (eTwist : scalarAt g.source.twist x = d) (eModulus : scalarAt g.source.modulus x = q)
    (eMesh : scalarAt g.source.mesh x = M) (eHorizon : scalarAt g.source.horizon x = Hz)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hM : Γ ⊢[PRAAx] le one M) (hHz : Γ ⊢[PRAAx] le (succ M) Hz)
    (hN : Γ ⊢[PRAAx] le (pw d (phi q)) (scalarAt g.source.cutoff x)) :
    Γ ⊢[PRAAx] le one (mass g x) := by
  have hr : Γ ⊢[PRAAx] le one (pw d (phi q)) :=
    pw_one_le (le_trans Common.one_le_two (SourceMassRow.two_le_prime hd)) _
  refine mass_of_row g (pw d (phi q)) x hr hN ?_
  rw [row_weight_at, eTwist, eModulus, eMesh, eHorizon]
  exact row_weight_power M Hz hq hd hc hM hHz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceMassGrid
