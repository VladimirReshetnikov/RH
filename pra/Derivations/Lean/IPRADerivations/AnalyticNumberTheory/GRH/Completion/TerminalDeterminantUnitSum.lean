import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantUnits

/-! Transpose the weighted unit correction at the original conductor. Extending the prime range to cover a norm denominator contributes exactly zero. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalOriginalGainTranspose (gainData aData totalParameters total_at aParameters a_at allUnits classOne)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeGainSum (totalBody aBody gainNumerator subst_data)
open TerminalPrimeGainTranspose (row_sum exchange)
open TerminalGainPrice (at_variable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transpose_units (z : SourceData) (w : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (units z*w)) N y ≐ allUnits z w N y := by
  let Q := scalarAt z.conductor y
  refine Prf.eqTrans ?_ (exchange totalBody (totalParameters z) w N Q y)
  ipra_sum_congr [_hi] using [Q,subst_scalarAt]
  have row := row_sum (Γ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift)
    totalBody (totalParameters z) w (var 0) (scalarAt z.conductor (Syn.shift y)) (Syn.shift y)
  rw [total_at] at row
  rw [inst2_mul,units_at]
  exact (mul_comm _ _).eqTrans row.eqSymm

theorem unit_sum (z : SourceData) (w : PTm 2) (N y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt z.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt z.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt z.near y) (scalarAt z.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt z.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt z.conductor y*scalarAt z.far y) (scalarAt z.base y))
    (inside : Γ ⊢[PRAAx] le (scalarAt z.far y) N) :
    Γ ⊢[PRAAx] ap2 (sumF (units z*w)) N y ≐ allUnits z w (scalarAt z.far y) y := by
  refine Prf.eqTrans ?_ (transpose_units z w _ y)
  ipra_sum_cut from inside [_small] with [hQ,hx,hN,hb,div] using [subst_scalarAt]
  rw [inst2_mul]
  exact mul_eq_zero_of_left (zero_after_far z _ (Syn.shift y)
    hQ hx hN hb div (le_add_right _ _)).andE₂

#print axioms transpose_units
#print axioms unit_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
