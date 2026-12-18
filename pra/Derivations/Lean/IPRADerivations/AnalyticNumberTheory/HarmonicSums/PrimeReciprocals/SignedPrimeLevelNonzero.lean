import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelImages

/-! # Nonvanishing in calibrated level comparisons

The local image tests give regularity for both determinant families.
In particular both level amounts and their ratio are nonzero.
-/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalChainVolume (value_volume)
open RationalDivision (divide rationalEq_symm)
open RationalLiftCompression (Lift)
open RationalPrimeValuation (nonzero congr_value)
open RationalPrimeValuationOrder (value_divide)
open RationalProductValues (regular)

variable {Δ : List (Fm PTm 2)} {v m S : PTm 1} {R : ZB} {T T' : PTm 2}

theorem LevelModel.nonzero_values (X : LevelModel) (hp : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le two (Syn.shift m))
    (hx : Δ ⊢[PRAAx] X.conditions v m)
    (reg : Δ ⊢[PRAAx] regular X.fiber.diagram.D (Syn.shift m) X.key) :
    Δ ⊢[PRAAx] nonzero (X.scalar m) ⋏ nonzero (X.amount m) := by
  have t := Fiber.reads (X.tests hx) reg
  have b := value_volume hp t.andE₁ t.andE₂.andE₁ t.andE₂.andE₂.andE₁ t.andE₂.andE₂.andE₂
  exact .andI (congr_value _ _ _ hp t.andE₂.andE₂.andE₁ (rationalEq_symm (X.scalar_read hm))).andE₁
    (congr_value _ _ _ hp b.andE₁ (rationalEq_symm (X.amount_read hm hx))).andE₁

theorem LiftComparison.nonzero_charged (W : LiftComparison) (X Y : LevelModel)
    (hp : Δ ⊢[PRAAx] prime (var 0)) (hm : Δ ⊢[PRAAx] le two (Syn.shift m))
    (hx : Δ ⊢[PRAAx] X.conditions v m) (hy : Δ ⊢[PRAAx] Y.conditions v m)
    (h : Δ ⊢[PRAAx] W.charged X.fiber Y.fiber R m S) :
    Δ ⊢[PRAAx] nonzero (divide (X.scalar m) (Y.scalar m)) ⋏
      nonzero (divide (X.amount m) (Y.amount m)) := by
  have x := X.nonzero_values hp hm hx h.andE₁
  have y := Y.nonzero_values hp hm hy h.andE₂.andE₁
  exact .andI (value_divide _ _ _ hp x.andE₁ y.andE₁).andE₁
    (value_divide _ _ _ hp x.andE₂ y.andE₂).andE₁

theorem LiftComparison.nonzero_ratios (W : LiftComparison) (X Y : LevelModel)
    (hp : Δ ⊢[PRAAx] prime (var 0)) (hm : Δ ⊢[PRAAx] le two (Syn.shift m))
    (hx : Δ ⊢[PRAAx] X.conditions v m) (hy : Δ ⊢[PRAAx] Y.conditions v m)
    (h : Δ ⊢[PRAAx] W.rawImages X Y T T' R m S) :
    Δ ⊢[PRAAx] nonzero (divide (X.scalar m) (Y.scalar m)) ⋏
      nonzero (divide (X.amount m) (Y.amount m)) :=
  W.nonzero_charged X Y hp hm hx hy (W.charged_of_images X Y hp hx hy h)

#print axioms LiftComparison.nonzero_ratios
#print axioms LevelModel.nonzero_values
#print axioms LiftComparison.nonzero_charged

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
