import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalOrbitCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinCeiling

/-!
# The root cap of the product-formula interface in the orbit comparison

`TerminalOrbitCeiling` feeds one monic norm into `TerminalOrbitComparison.scalar`. Its datum has a
monic `F`, a scalar `G`, a cap table, a power, a degree, a denominator and a signed exponent, and its
archimedean input `Data.determinant` is a bound for the determinant of the embedded multiplication
matrix by the computable ceiling of the exponential of the exponent.

`TerminalLatticeSampleJoin.rank_and_cap` derives, for a sampled Gram frame, the two archimedean
inputs of the other interface: `TerminalJoinCeiling.scalarFullRank` and
`TerminalJoinCeiling.archimedeanRootCap`, a bound for every root product of the characteristic
polynomial of the same matrix by the ceiling at a precision that may be chosen. No module connected
the two. They fit without further work:

* `full_of_rank`: `scalarFullRank F G deg` is `Data.full` of the datum, by definition.
* `determinant_of_cap`: `archimedeanRootCap` at the precision `ceilingClock`, with the completion
  exponent as exponent, gives `Data.determinant`, because the determinant is bounded by the root
  product bound (`GaussianCharacteristicDeterminantProduct.determinant_bound`).
* `scalar_of_root_cap`: `1 ≤ M` and the witness `scalarAtCutoff11` from the two source guards, the
  cutoff floor, the orbit requirements, `1 ≤ deg, S, D`, `scalarFullRank`, `archimedeanRootCap`, the
  valuation bounds `Data.places` and the integer balance `Data.price`. It is
  `TerminalOrbitComparison.scalar` with `TerminalOrbitCeiling.Data.checks`.

Not proved: the orbit requirements, the full rank, the root cap, the valuation bounds and the
balance. `TerminalSignedCeiling.scalar11_of_cap_balance` is the analogous statement with the greedy
data in place of the orbit requirements.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitRootCap

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open SpreadRamifiedOrbit (requirements)
open TerminalCompletionCeilingHeight (ceilingClock)
open TerminalCompletionExponential (completionExponent)
open TerminalJoinCeiling (scalarFullRank archimedeanRootCap)
open TerminalOrbitCeiling (Data target)
open TerminalOrbitComparison (Columns)

variable {Γ : List (Fm PTm 1)}

/-- The datum of `TerminalOrbitCeiling` for the scalar `G` in the monic algebra of `F`, with the
completion exponent `r·a + (k−r)·e` as its exponent. -/
def datum (F G caps extra S deg D k r : PTm 1) (a e : ZT 1) : Data :=
  ⟨F, G, caps, extra, S, deg, D, completionExponent k r a e⟩

/-- Full rank in the form of `TerminalJoinCeiling` is the full rank of the datum. -/
theorem full_of_rank (F G caps extra S deg D k r : PTm 1) (a e : ZT 1)
    (h : Γ ⊢[PRAAx] scalarFullRank F G deg) :
    Γ ⊢[PRAAx] (datum F G caps extra S deg D k r a e).full :=
  h

/-- The root cap at the clock of the computable ceiling gives the determinant bound of the datum. -/
theorem determinant_of_cap (F G caps extra S deg K D k r : PTm 1) (a e : ZT 1)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hD : Γ ⊢[PRAAx] le one D)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K D k r
      (ceilingClock D (completionExponent k r a e)) a e) :
    Γ ⊢[PRAAx] (datum F G caps extra S deg D k r a e).determinant := by
  have price := TerminalPlaceCeiling.prices D deg S (completionExponent k r a e) hD
  exact GaussianCharacteristicDeterminantProduct.determinant_bound _ _ _ _ K hdeg
    price.andE₁.andE₂ roots

/-- **The scalar witness from the root cap in the orbit comparison.** -/
theorem scalar_of_root_cap (s : Inputs) (t M : PTm 1) (c : Columns) (H gp gm : PTm 1)
    (F G caps extra S deg K D k r : PTm 1) (a e : ZT 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (orbits : Γ ⊢[PRAAx] requirements s cutoffCoordinate t M c.preimage c.spanRank c.projected
      c.target c.blocks c.interior c.factors c.scale c.moment c.datum)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K D k r
      (ceilingClock D (completionExponent k r a e)) a e) :
    let z := datum F G caps extra S deg D k r a e
    (Γ ⊢[PRAAx] z.places) → (Γ ⊢[PRAAx] z.price (target s t M c H gp gm)) →
    (Γ ⊢[PRAAx] le one M ⋏ scalarAtCutoff11 s t M) := by
  intro z places finite
  exact TerminalOrbitComparison.scalar s t M c z.height H gp gm sources large
    (Data.checks z s t M c H gp gm hM orbits (.andI hdeg (.andI hS hD))
      (full_of_rank F G caps extra S deg D k r a e fullRank)
      (determinant_of_cap F G caps extra S deg K D k r a e hdeg hD roots) places finite)

#print axioms determinant_of_cap
#print axioms scalar_of_root_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitRootCap
