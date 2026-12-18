import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeValueReadings
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Read the powers of a rational family at every prime

The numerator and denominator programs take the row and the
family parameter separately. The value program ignores the prime
in the second argument. Both projections of the outer index are
used directly, so this holds even for gaps in the pairing code. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (inst2_congr)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalValueClearing (fraction subst_fraction)

def atPair (C : PTm 2) := inst2 C (fstT (var 0 : PTm 1)) (sndT (var 0))

def powerReadings (C D : PTm 2) (c : PTm 1) :=
  inst2 (power (fraction C D) (scalarAt c (var 1))) (var 0 : PTm 2) (sndT (var 1))

theorem power_reading {n : ℕ} {Γ : List (Fm PTm n)}
    (C D : PTm 2) (c : PTm 1) (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (powerReadings C D c) i (pairT p x) ≐
      power (fraction (inst2 C i x) (inst2 D i x)) (scalarAt c x) := by
  let f := power (fraction C D) (scalarAt c (var 1 : PTm 2))
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT p x] (inst2 f _ _) ≐ _
  rw [subst_inst2]
  simp only [subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := inst2_congr (Γ := Γ) f (.eqRefl i) (snd_pair p x)
  simpa only [inst2,f,subst_power,subst_fraction,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using h

theorem floor_power_readings {Γ : List (Fm PTm 1)} (s : Scale) (C D : PTm 2)
    (hc : Γ ⊢[PRAAx] le one (atPair C)) (hd : Γ ⊢[PRAAx] le one (atPair D)) :
    Γ ⊢[PRAAx] floorReadings s.index (powerReadings C D s.c) (atPair C) (atPair D) := by
  apply floor_readings_of_power hc hd
  ipra_enter [_hi,_hp]
  apply rationalEq_of_eq
  simp only [atPair,Scale.index,atIndex,subst_inst2,subst_fstT,subst_sndT,
    subst_scalarAt,Syn.subst_var,show (0 : Fin 1).succ = 1 from rfl]
  exact power_reading C D s.c _ _ _

#print axioms power_reading
#print axioms floor_power_readings

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
