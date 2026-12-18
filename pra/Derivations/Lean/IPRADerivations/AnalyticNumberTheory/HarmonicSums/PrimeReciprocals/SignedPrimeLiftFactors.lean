import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftPrices
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFactorRows

/-! # Price the rational multiplier directly

At any single prime the image comparison certifies nonsingularity of
every lift. Once the cutoff includes two, the logarithm of the actual
multiplier can therefore be used without a separate operator bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LiftComparison

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open PhiLower (prime_two)
open Primes (prime)
open RationalLiftCompression (Lift gram_of_pairing multiplier_nonzero)
open RationalLogarithmRate (factorRow scalarFactors scalarFactors_of_regular)
open RationalProductValues (regular subst_regular)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  (W : LiftComparison) (X Y : LevelModel)
  {T T' : PTm 2} {v m N D : PTm 1} {read test : Fm PTm 2}

theorem regular_of_imageData (h : Δ ⊢[PRAAx] W.imageData X Y T T' m) :
    Δ ⊢[PRAAx] regular W.L.factor (Syn.shift m) (Syn.shift W.u) := by
  unfold regular
  ipra_enter [hi]
  have inputs := (h.allOpen.wk.impE hi).andE₂.andE₂
  unfold Lift.pairingInputs at inputs
  ipra_rcases inputs as ⟨hs,hp,_,_,_,hm,_,ha,_,_,_⟩
  rw [Lift.factor_at]
  exact multiplier_nonzero (gram_of_pairing hs hp ha) ha hm

theorem regular_of_levelData (hn : Γ ⊢[PRAAx] lt two N)
    (h : Γ ⊢[PRAAx] W.levelData X Y T T' v m N read test) :
    Γ ⊢[PRAAx] regular W.L.factor m W.u := by
  have every : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      regular W.L.factor (Syn.shift m) (Syn.shift W.u)) := by
    ipra_enter [hi,hp]
    have a := (h.allOpen.wk.wk.impE hi).impE hp
    ipra_rcases a as ⟨_,_,_,_,_,images⟩
    exact W.regular_of_imageData X Y images
  ipra_elim every at two with [hn,prime_two] using [subst_prime,subst_regular]

theorem scalarFactors_of_levelData (hd : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] lt two N)
    (h : Γ ⊢[PRAAx] W.levelData X Y T T' v m N read test) :
    Γ ⊢[PRAAx] scalarFactors W.L.factor (factorRow W.L.factor W.u D) m W.u D (var 0) :=
  scalarFactors_of_regular hd (W.regular_of_levelData X Y hn h)

#print axioms regular_of_imageData
#print axioms regular_of_levelData
#print axioms scalarFactors_of_levelData

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LiftComparison
