import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNetTest

/-! Separate the two positive parts of the local gain. The full unit row has the same support as the class-one row even when the determinant denominator extends farther. -/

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

def units (z : SourceData) : PTm 2 :=
  ap2 (sumF totalBody) (scalarAt z.conductor (var 1)) (totalParameters z)

def principal (z : SourceData) : PTm 2 :=
  ap2 (sumF aBody) (scalarAt z.conductor (var 1)) (aParameters z)

theorem units_at (z : SourceData) (p y : PTm n) :
    inst2 (units z) p y =
      ap2 (sumF totalBody) (scalarAt z.conductor y) (gainData z p y) := by
  simp only [units,inst2,subst_ap2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one]
  exact congrArg (ap2 (sumF totalBody) _) (total_at z p y)

theorem principal_at (z : SourceData) (p y : PTm n) :
    inst2 (principal z) p y =
      ap2 (sumF aBody) (scalarAt z.conductor y) (aData z p y) := by
  simp only [principal,inst2,subst_ap2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one]
  exact congrArg (ap2 (sumF aBody) _) (a_at z p y)

theorem gain_split (z : SourceData) (p y : PTm n) :
    inst2 z.signed.pos p y =
      scalarAt z.lifts y*(inst2 (principal z) p y+scalarAt z.rank y*inst2 (units z) p y)*
        (scalarAt z.baseLogDen y*scalarAt z.baseLogDen y) := by
  rw [z.gain_at,principal_at,units_at]
  rfl

theorem zero_after_far (z : SourceData) (p y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt z.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt z.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt z.near y) (scalarAt z.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt z.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt z.conductor y*scalarAt z.far y) (scalarAt z.base y))
    (late : Γ ⊢[PRAAx] le (scalarAt z.far y) p) :
    Γ ⊢[PRAAx] inst2 (principal z) p y ≐ zero ⋏ inst2 (units z) p y ≐ zero := by
  have hp := le_trans hx (le_trans hN late)
  have both : Γ ⊢[PRAAx] one*(inst2 (principal z) p y+one*inst2 (units z) p y) ≐ zero := by
    rw [principal_at,units_at]
    exact TerminalOriginalPrimeGainSum.zero_after_far (scalarAt z.twist y) p (scalarAt z.modulus y)
      _ (scalarAt z.places y) _ _ _ one one hQ hp hx hN hb div late
  ipra_rw [one_mul,one_mul] at both
  exact .andI (Common.add_eq_zero_left both) (Common.add_eq_zero_right both)

#print axioms units_at
#print axioms principal_at
#print axioms gain_split
#print axioms zero_after_far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
