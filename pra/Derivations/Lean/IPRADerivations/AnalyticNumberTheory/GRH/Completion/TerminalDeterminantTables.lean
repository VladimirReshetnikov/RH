import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantDimensions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalMaximalContext

/-! The scalar witness from any table at the computed dimensions.
`TerminalDeterminantProduct.scalar` holds for an arbitrary table and
leaves the rank, the width and the translate count as hypotheses.
`dimensions` supplies them at explicit values. Together they give the
witness from two statements about the table alone: its cleared product
inequality and its integer balance at the resulting target. The table,
its cutoff, the denominator and the exponent stay free, also in a
maximal consistent extension, where they may depend on the extension.

Nothing is proved about any particular table. With a table that has
no entries the two statements are the scalar inequality itself. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantTables

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalContext (Uses Consistent close)
open TerminalDeterminantProduct (product target scalar rank width steps dimensions)

variable {Γ : List (Fm PTm 1)}

/-- The integer balance of a table at the target of the computed dimensions. -/
def payment (s : Inputs) (t B k T C D : PTm 1) (a : ZT 1) : Fm PTm 1 :=
  let R := TerminalPlacePrice.mesh T C one D
  TerminalPlaceSchedule.balance T C one D R (R*C) a
    (target s t B (rank s t B k) (width s t B k) (steps s t B k) one)

/-- **Any table.** The cleared product inequality and the balance of one table give the scalar
witness at the scale `B`, for every positive repetition count. -/
theorem scalar_of_table (s : Inputs) (t B k T C D : PTm 1) (a : ZT 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] product T C D a)
    (pay : Γ ⊢[PRAAx] payment s t B k T C D a) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t B := by
  ipra_rcases dimensions s t B k sources large hB hk as ⟨hr,fit,frac,count⟩
  exact scalar s t B _ _ _ one T C D a sources large hB hr fit frac count hd bound pay

/-- The same in a maximal consistent extension. The table and its parameters may depend on it. -/
theorem scalar_member {Ω : Set (Fm PTm 1)} (max : Maximal Consistent Ω)
    (s : Inputs) (t B k T C D : PTm 1) (a : ZT 1)
    (sources : (source s.leftModulus s.twist ⋏ source s.rightModulus s.twist) ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (hB : le one B ∈ Ω) (hk : le one k ∈ Ω) (hd : le one D ∈ Ω)
    (bound : product T C D a ∈ Ω)
    (pay : payment s t B k T C D a ∈ Ω) :
    scalarAtCutoff11 s t B ∈ Ω := by
  let Δ : List (Fm PTm 1) := [source s.leftModulus s.twist ⋏ source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) cutoffCoordinate, le one B, le one k, le one D,
    product T C D a, payment s t B k T C D a]
  have use : Uses Ω Δ := by
    intro b hb
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact close max use (scalar_of_table s t B k T C D a (.hyp (by simp [Δ])) (.hyp (by simp [Δ]))
    (.hyp (by simp [Δ])) (.hyp (by simp [Δ])) (.hyp (by simp [Δ])) (.hyp (by simp [Δ]))
    (.hyp (by simp [Δ])))

#print axioms scalar_of_table
#print axioms scalar_member

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantTables
