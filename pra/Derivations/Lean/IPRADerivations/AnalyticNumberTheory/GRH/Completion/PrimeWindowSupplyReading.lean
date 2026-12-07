import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyCofinal

/-!
# What the prime-window supply of the cofinal principal level says

The hypothesis `supply` of `PrimeRemainderCofinalPrincipalLevel.principal_norm_at_cofinal_base` is
`allAvailable Q b W (classCount d Q b W)`. This module unfolds it.

* `all_available_reading`: `allAvailable Q b W h` is literally the formula

      ∀ i (i ≤ h → ∃ p (1 ≤ primeCode p ∧ p mod Q = 1 ∧
                        b^10 · 2^(2·i·W) ≤ p ∧ p ≤ b^10 · 2^((2·i+1)·W))).

* `all_available_at`: at every index `i ≤ h` it gives a prime `p ≡ 1 (mod Q)` in the dyadic window
  `[L, 2^W · L]` with `L = b^10 · 2^(2·i·W)`.
* `cofinal_parameters`: at the cofinal arguments the modulus is
  `Q = (q·d)^(2·(fieldExponent x + 6))`, the width is `W = a²` with
  `a = chosenNearScale x (nearExponent t)`, and the base is
  `b = weightBase (conductor q x) (farCutoff s x t)`, where `q = s.leftModulus`, `d = s.twist`.
* `cofinal_window_count`: the last index is `classCount d Q b W = d + 1`, so there are `d + 2`
  windows.
* `cofinal_window_data`: for every index `i ≤ d + 1` the window is `[L, 2^W · L]` with
  `2^W ≤ L` and `2^W · L ≤ 2^(W^13)`, and `Q ≤ W^(windowPower q d (nearExponent t))`.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleMultiple (weightBase)
open PrimeRemainderAdmissibleRanks (fieldExponent)
open PrimeRemainderAdmissibleScale (chosenNearScale)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (nearExponent)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_modulus_bound cofinal_window_range
  cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPrincipalPrimeWindows (lower upper subst_lower subst_upper)
open PrincipalLevelComputedNorm (classCount class_count_eq)
open PrincipalLevelModulus (progressionModulus twist_residue windowPower)
open PrincipalLevelPrimeWindowScan (allAvailable available intervalAvailable)
open PrimeWindowSupplyReduction (interval_available_mono interval_of_available upper_eq)

section Generic

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The supply statement, unfolded. The outer bound variable is the window index and the inner
bound variable is the prime. -/
theorem all_available_reading (Q b W h : PTm n) :
    allAvailable Q b W h =
      .all (le (var 0) (Syn.shift h) ⟶
        .ex (le one (ap1 primeCode (var 0)) ⋏
          (rem (var 0) (Syn.shift (Syn.shift Q)) ≐ one) ⋏
          le (pw (Syn.shift (Syn.shift b)) (num 10)*
            pw two (two*Syn.shift (var 0)*Syn.shift (Syn.shift W))) (var 0) ⋏
          le (var 0) (pw (Syn.shift (Syn.shift b)) (num 10)*
            pw two ((two*Syn.shift (var 0)+one)*Syn.shift (Syn.shift W))))) := rfl

/-- The supply statement at one index: a prime of the progression in the dyadic window of length
`W` that starts at the lower endpoint. -/
theorem all_available_at (Q b W h i : PTm n) (supply : Γ ⊢[PRAAx] allAvailable Q b W h)
    (live : Γ ⊢[PRAAx] le i h) :
    Γ ⊢[PRAAx] intervalAvailable Q (lower b W i) (pw two W*lower b W i) := by
  have one : Γ ⊢[PRAAx] available Q b W i := by
    ipra_elim supply at i with [live]
      using [allAvailable, available, PrimeRemainderPrincipalPrimeWindows.windowRow, subst_ap1,
        subst_le, subst_lower, subst_upper, rem, subst_ap2, one, subst_up_shift']
  exact interval_available_mono Q (lower b W i) (upper b W i) (lower b W i) (pw two W*lower b W i)
    (le_refl _) (le_congr (.eqRefl _) (upper_eq b W i) (le_refl _)) (interval_of_available Q b W i one)

end Generic

variable {Γ : List (Fm PTm 1)}

/-- The modulus, the width and the base of the cofinal supply statement as explicit terms. -/
theorem cofinal_parameters (s : Inputs) (x t : PTm 1) :
    progressionModulus s.leftModulus s.twist x =
        pw (s.leftModulus*s.twist) (two*(fieldExponent x+num 6)) ∧
      windowWidth s x t = pw (chosenNearScale x (nearExponent t)) two ∧
      cofinalBase s x t = weightBase (conductor s.leftModulus x) (farCutoff s x t) :=
  ⟨rfl, rfl, rfl⟩

/-- The last window index of the cofinal supply statement is the twist plus one. -/
theorem cofinal_window_count (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    Γ ⊢[PRAAx] classCount s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t) ≐ s.twist+one :=
  class_count_eq _ _ _ _ (twist_residue s.leftModulus s.twist srcF.andE₁ sixteen twistDivides)

/-- Every cofinal window is the dyadic window `[L, 2^W · L]` at its lower endpoint `L`, both
endpoints lie between `2^W` and `2^(W^13)`, and the modulus is at most a fixed power of `W`. -/
theorem cofinal_window_data (s : Inputs) (x t i : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hi : Γ ⊢[PRAAx] le i (s.twist+one)) :
    let Q := progressionModulus s.leftModulus s.twist x
    let b := cofinalBase s x t
    let W := windowWidth s x t
    let L := lower b W i
    Γ ⊢[PRAAx] (upper b W i ≐ pw two W*L) ⋏ le (pw two W) L ⋏
      le (pw two W*L) (pw two (pw W (num 13))) ⋏
      le Q (pw W (windowPower s.leftModulus s.twist (nearExponent t))) := by
  intro Q b W L
  have count := cofinal_window_count (Γ := Γ) s x t srcF sixteen twistDivides
  have range := cofinal_window_range s x t i srcF srcG large sixteen twistDivides
    (le_congr (.eqRefl i) count.eqSymm hi)
  have read := upper_eq (Γ := Γ) b W i
  have floor := le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact .andI read (.andI range.andE₁
    (.andI (le_congr read (.eqRefl _) range.andE₂) (cofinal_modulus_bound s x t floor)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyReading
