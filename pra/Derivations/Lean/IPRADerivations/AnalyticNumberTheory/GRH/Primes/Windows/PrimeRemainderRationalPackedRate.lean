import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPackedSource

/-! The scalar rational-grid programs on a packed mesh input read the
same physical numerator and denominator as the original literal node. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedRate

open_ipra
open PrimeRemainderRationalPackedSource (index index_at liftGrid liftScalar lifted_scalar_at scalar_lift_at)
open PrimeRemainderRationalPhysicalEntryFold (physicalDenominator physicalNumerator)
open PrimeRemainderRationalPhysicalRatioPrograms
  (denominator_at denominatorProgram numerator_at numeratorProgram subst_physicalDenominator subst_physicalNumerator)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packedNumerator (grid : Grid) (Q l L r : PTm 1) : PTm 1 :=
  numeratorProgram (liftGrid grid) (liftScalar Q) (liftScalar l) (liftScalar L) (liftScalar r) index

def packedDenominator (grid : Grid) (Q l L r : PTm 1) : PTm 1 :=
  denominatorProgram (liftGrid grid) (liftScalar Q) (liftScalar l) (liftScalar L) (liftScalar r) index

/-- The packed numerator is the exact literal mesh numerator at index j. -/
theorem packed_numerator_at (grid : Grid) (Q l L r : PTm 1) (j x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (packedNumerator grid Q l L r) (pairT j x) ≐
      physicalNumerator grid x (scalarAt Q x) (scalarAt l x) (scalarAt L x) (scalarAt r x) j := by
  let y := pairT j x
  let q := scalarAt (liftScalar Q) y
  let h := scalarAt (liftScalar l) y
  let k := scalarAt (liftScalar L) y
  let p := scalarAt (liftScalar r) y
  let i := scalarAt index y
  have lift : physicalNumerator (liftGrid grid) y q h k p i =
      physicalNumerator grid (sndT y) q h k p i := by
    simp only [physicalNumerator,liftGrid,scalar_lift_at]
  change Γ ⊢[PRAAx] scalarAt
    (numeratorProgram (liftGrid grid) (liftScalar Q) (liftScalar l) (liftScalar L) (liftScalar r) index) y ≐ _
  rw [numerator_at]
  change Γ ⊢[PRAAx] physicalNumerator (liftGrid grid) y q h k p i ≐ _
  rw [lift]
  ipra_congr (physicalNumerator grid (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [snd_pair j x,lifted_scalar_at Q j x,lifted_scalar_at l j x,lifted_scalar_at L j x,
      lifted_scalar_at r j x,index_at j x] using [subst_physicalNumerator]

/-- The packed denominator is the exact literal mesh denominator at index j. -/
theorem packed_denominator_at (grid : Grid) (Q l L r : PTm 1) (j x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (packedDenominator grid Q l L r) (pairT j x) ≐
      physicalDenominator grid x (scalarAt Q x) (scalarAt l x) (scalarAt L x) (scalarAt r x) j := by
  let y := pairT j x
  let q := scalarAt (liftScalar Q) y
  let h := scalarAt (liftScalar l) y
  let k := scalarAt (liftScalar L) y
  let p := scalarAt (liftScalar r) y
  let i := scalarAt index y
  have lift : physicalDenominator (liftGrid grid) y q h k p i =
      physicalDenominator grid (sndT y) q h k p i := by
    simp only [physicalDenominator,liftGrid,scalar_lift_at]
  change Γ ⊢[PRAAx] scalarAt
    (denominatorProgram (liftGrid grid) (liftScalar Q) (liftScalar l) (liftScalar L) (liftScalar r) index) y ≐ _
  rw [denominator_at]
  change Γ ⊢[PRAAx] physicalDenominator (liftGrid grid) y q h k p i ≐ _
  rw [lift]
  ipra_congr (physicalDenominator grid (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [snd_pair j x,lifted_scalar_at Q j x,lifted_scalar_at l j x,lifted_scalar_at L j x,
      lifted_scalar_at r j x,index_at j x] using [subst_physicalDenominator]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedRate
