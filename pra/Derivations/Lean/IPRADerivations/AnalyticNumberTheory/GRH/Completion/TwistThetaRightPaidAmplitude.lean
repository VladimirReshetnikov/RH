import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletCaps
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! A tighter norm bound for the literal retained character observations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightPaidAmplitude

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody raw_character_at raw_mobius_character_at)
open TwistThetaCoefficientPhaseTransfer (nativeData subst_nativeData subst_phaseClock)
open TwistThetaOrdinaryAmplitudes (mobius_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sample_cap (q o c s i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (paid : Γ ⊢[PRAAx] le (num 7) (unit (succ s))) :
    Γ ⊢[PRAAx] bounded (sample q o c (succ i)) (num 8) (num 7) := by
  let U := unit (succ s)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have h7 : Γ ⊢[PRAAx] le one (num 7) := by ipra_pos
  have pay : Γ ⊢[PRAAx] le ((U+one)*num 7) (num 8*U) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ (le_refl (num 7*U)) paid)
  exact bounded_radius_mono _ _ _ _ _ hU h7 pay (sample_bound q o c (succ i) (succ s) hq ho late)

/-- Both original coefficient bodies obey the tighter radius at the same clock. -/
theorem raw_amplitude_caps (Q o c s C : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (paid : Γ ⊢[PRAAx] le (num 7) (unit (succ s))) :
    let x := nativeData Q o c s
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift C) ⟶
        bounded (inst2 rawCharacterBody (var 0) (Syn.shift x)) (num 8) (num 7) ⋏
        bounded (inst2 rawMobiusCharacterBody (var 0) (Syn.shift x)) (num 8) (num 7)) := by
  intro x
  have selected := selected_induces Q o hQ ho
  unfold induces at selected
  ipra_rcases selected as ⟨good, _, index, _⟩
  have hq := Common.pos_of_one_le good
  ipra_enter [_hi] with [hq, index, late, paid]
    using [x, subst_nativeData, subst_bounded, subst_inst2, subst_count, subst_phaseClock, subst_unit]
  ipra_scope k sh Δ
  let q := conductor (sh Q) (sh o)
  let o' := primitiveOrdinal (sh Q) (sh o)
  have cap := sample_cap (Γ := Δ) q o' (sh c) (sh s) k hq index late paid
  ipra_split
  · exact bound_congr (raw_character_at q o' (sh c) (sh s) k).eqSymm (.eqRefl _) (.eqRefl _) cap
  · exact bound_congr (raw_mobius_character_at q o' (sh c) (sh s) k).eqSymm (one_mul _) (.eqRefl _)
      (bounded_product_one_left (by ipra_pos) (mobius_bounded (succ k)) cap)

#print axioms raw_amplitude_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightPaidAmplitude
