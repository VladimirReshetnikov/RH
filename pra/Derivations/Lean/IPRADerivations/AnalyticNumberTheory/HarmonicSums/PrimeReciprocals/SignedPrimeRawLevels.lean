import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelImages

/-! # Test the two operator models from their raw local data

The diagram admits two independent sets of coordinates. Only the
products of their comparison scalars are identified. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LiftComparison

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

variable {Γ : List (Fm PTm 1)} (W : LiftComparison) (X Y : LevelModel)
  {T T' : PTm 2} {R : ZB} {v m S N : PTm 1} {read test : Fm PTm 2}

def rawLevels (T T' : PTm 2) (R : ZB) (v m S N : PTm 1) (read test : Fm PTm 2) :=
  let n := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    X.conditions v m ⋏ Y.conditions v m ⋏
    rationalEq (scalarProduct X.A n X.key) (scalarProduct Y.A n Y.key) ⋏ read ⋏ test ⋏
    W.rawImages X Y T T' R m S)

theorem levels_of_raw (hm : Γ ⊢[PRAAx] le two m)
    (h : Γ ⊢[PRAAx] W.rawLevels X Y T T' R v m S N read test) :
    Γ ⊢[PRAAx] W.levelTests X Y R v m S N read test := by
  unfold levelTests
  ipra_enter [hi,hp] with [hm]
  have a := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases a as ⟨hx,hy,same,cmp,data,raw⟩
  exact W.level_point_of_raw X Y hm hx hy same cmp data raw

#print axioms levels_of_raw

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LiftComparison
