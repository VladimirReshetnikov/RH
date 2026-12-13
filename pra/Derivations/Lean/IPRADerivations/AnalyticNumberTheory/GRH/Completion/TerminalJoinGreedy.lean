import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinPayments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalAmountReserve

/-!
# The product-formula interface with the computed family and the guards alone

`TerminalJoinPayments.scalar11_of_completion_ceiling_minimal` derives the witness `scalarAtCutoff11`
from the guards, a selected family (`1 ≤ r ≤ dim`, `rankFraction`, `translateCount`), the size guard
`20 ≤ r·U` and four hypotheses on the long completion. Two of these groups are already derived
elsewhere in the library, and this module uses those derivations.

* `TerminalAmountReserve.funded` proves, from the public guards, that one index charge is at least
  one and that a hundred of them fit in the loss unit. Hence `100 ≤ U` (`loss_large`) and
  `20 ≤ r·U` for every `r ≥ 1` (`reserve_room`). `scalar11_of_completion_ceiling_guarded` is the
  minimal statement without the size guard.
* `SpreadGreedyScalar.selection` computes the rank and the translate count from the data of one
  greedy sequence of translates and proves the rank fraction, `1 ≤ r ≤ dim` and the translate count.
  `scalar11_of_greedy_ceiling` is the witness for that family.

The hypotheses of `scalar11_of_greedy_ceiling` are the two source guards, the cutoff floor, `1 ≤ M`,
the greedy data, `1 ≤ deg, S, Dc`, and `scalarFullRank`, `primeCertificates`, `archimedeanRootCap`
and `finitePlaceBudget`. The last four are not proved here.
`TerminalLatticeSampleJoin.scalar11_of_frame` applies this statement to a sampled Gram frame and
derives `scalarFullRank` and `archimedeanRootCap` there; `primeCertificates` and `finitePlaceBudget`
remain inputs of that statement. `TerminalSignedProducer.scalar_short` reaches the same witness from
the same greedy data through a different height interface (a nonzero rational with valuation and
absolute-value bounds); this module does not replace it.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinGreedy

open_ipra
open LeanProofs.IPRA.Analysis
open RationalMonicFiniteHeight (primeCertificates)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open SpreadGreedyScalar (rank translates data selection)
open TerminalJoinNearBound (loss shortPosHalf shortNegHalf rankFraction translateCount)
open TerminalJoinCeiling (scalarFullRank archimedeanRootCap finitePlaceBudget)
open TerminalJoinPayments

variable {Γ : List (Fm PTm 1)}

/-- The loss unit is at least one hundred, from the public guards. -/
theorem loss_large (s : Inputs) (n t M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le (num 100) (loss s n t M) := by
  ipra_rcases TerminalAmountReserve.funded s n t M srcF srcG large hM as ⟨pos,pay⟩
  ipra_le! with [pos,pay]

/-- Twenty fits in `r` loss units for every positive `r`. -/
theorem reserve_room (s : Inputs) (n t M r : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n) (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le (num 20) (r*loss s n t M) := by
  have m := Common.mul_le_mul hr (loss_large s n t M srcF srcG large hM)
  ipra_le! with [m]

/-- **The witness `scalarAtCutoff11` without the size guard.** The hypotheses of
`TerminalJoinPayments.scalar11_of_completion_ceiling_minimal` without `20 ≤ r·U`. -/
theorem scalar11_of_completion_ceiling_guarded (s : Inputs)
    (t M r dim height gp gm translates dimR : PTm 1)
    (F G T W S deg K Dc k pCap : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r dim)
    (count : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t M translates dimR dim)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W (coverageCutoff F G S deg) S deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s cutoffCoordinate t M (loss s cutoffCoordinate t M)
      r dim height
      (shortPosHalf s cutoffCoordinate t M r height gp (upperReserve s cutoffCoordinate t M r two))
      (shortNegHalf s cutoffCoordinate t M r gm)
      gp gm translates dimR T (coverageCutoff F G S deg) S deg Dc (ceilingAllowance Dc k r pCap a e)
      k a e) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t M :=
  scalar11_of_completion_ceiling_minimal s t M r dim height gp gm translates dimR
    F G T W S deg K Dc k pCap a e srcF srcG large hM hr hrv rank count hdeg hS hDc
    (reserve_room s cutoffCoordinate t M r srcF srcG large hM hr) fullRank places roots finitePaid

/-- **The witness `scalarAtCutoff11` for the greedy family.** The rank and the translate count are
those computed from one greedy sequence of translates; the family hypotheses are replaced by the
data of that sequence. -/
theorem scalar11_of_greedy_ceiling (s : Inputs) (t M : PTm 1) (q R P : PTm 2)
    (dim d dimR f Z A B y height gp gm : PTm 1)
    (F G T W S deg K Dc k pCap : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (obs : Γ ⊢[PRAAx] data s cutoffCoordinate t M q R P dim d dimR f Z A B y)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc) :
    let n := cutoffCoordinate
    let r := rank s n t M q R dim dimR y
    let τ := translates s n t M dim dimR
    (Γ ⊢[PRAAx] scalarFullRank F G deg) →
    (Γ ⊢[PRAAx] primeCertificates F G T W (coverageCutoff F G S deg) S deg) →
    (Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e) →
    (Γ ⊢[PRAAx] finitePlaceBudget s n t M (loss s n t M) r dim height
      (shortPosHalf s n t M r height gp (upperReserve s n t M r two))
      (shortNegHalf s n t M r gm)
      gp gm τ dimR T (coverageCutoff F G S deg) S deg Dc (ceilingAllowance Dc k r pCap a e) k a e) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n r τ fullRank places roots finitePaid
  ipra_rcases selection s n t M q R P dim d dimR f Z A B y srcF srcG large hM obs as
    ⟨frac,hr,hv,count⟩
  exact scalar11_of_completion_ceiling_guarded s t M r dim height gp gm τ dimR
    F G T W S deg K Dc k pCap a e srcF srcG large hM hr hv frac count hdeg hS hDc
    fullRank places roots finitePaid

#print axioms loss_large
#print axioms scalar11_of_completion_ceiling_guarded
#print axioms scalar11_of_greedy_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinGreedy
