import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDeterminantCharges
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCalibratedDeterminants

/-! # Level models with identity starting forms

The two starting forms play no role in the scalar, the total volume,
or the normalized determinant of a single step. Choose them explicitly
and retain only the conditions on the operators and scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LevelModel

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalDivision (divide divide_rationalEq_congr)
open RationalLiftChainExchange (triangleRegular)
open RationalLiftChainExchange renaming inst1 → readAt
open RationalMatrixAlgebra (identityMat)
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular)
open RationalPulledMetric (common commuting common_regular identity_live scaledDet regular_relative
  relative_scaled)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)} {v m N : PTm 1}
  {read test : Fm PTm 2} (X Y : LevelModel)

def canonical : LevelModel :=
  { X with H := identityMat X.d, B := common (identityMat X.d) }

def step := scaledDet X.A X.S X.d X.q

def required (v m : PTm 1) :=
  let n := Syn.shift m
  readAt X.d X.key ≐ Syn.shift v ⋏ commuting X.S X.d n X.key ⋏
    regular X.A n X.key ⋏ nonzero (readAt X.Z X.key) ⋏ triangleRegular X.C n X.key ⋏
    regular X.step n X.key

theorem required_of_live (h : Δ ⊢[PRAAx] X.conditions v m)
    (e : Δ ⊢[PRAAx] regular X.fiber.diagram.D (Syn.shift m) X.key) :
    Δ ⊢[PRAAx] X.required v m := by
  dsimp only [conditions] at h
  ipra_rcases h as ⟨dim,comm,_,ha,hb,hz,hc⟩
  exact .andI dim (.andI comm (.andI ha (.andI hz (.andI hc
    ((regular_relative X.A X.S X.q hb).mp e)))))

theorem canonical_tests (h : Δ ⊢[PRAAx] X.required v m) :
    Δ ⊢[PRAAx] X.canonical.conditions v m ⋏
      regular X.canonical.fiber.diagram.D (Syn.shift m) X.key := by
  dsimp only [required] at h
  ipra_rcases h as ⟨dim,comm,ha,hz,hc,reg⟩
  have hi := identity_live (Γ := Δ) X.d X.key
  have hb := common_regular (Syn.shift m) hi
  exact .andI (.andI dim (.andI comm (.andI hi (.andI ha (.andI hb (.andI hz hc))))))
    ((regular_relative X.A X.S X.q hb).mpr reg)

def basicLevels (v m N : PTm 1) (read test : Fm PTm 2) :=
  let n := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    X.required v m ⋏ Y.required v m ⋏
    rationalEq (scalarProduct X.A n X.key) (scalarProduct Y.A n Y.key) ⋏ read ⋏ test)

theorem basic_of_direct (h : Γ ⊢[PRAAx] X.directLevels Y v m N read test) :
    Γ ⊢[PRAAx] X.basicLevels Y v m N read test := by
  dsimp only [basicLevels]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,cmp,data,live⟩
  exact .andI (X.required_of_live hx live.andE₁) (.andI (Y.required_of_live hy live.andE₂)
    (.andI same (.andI cmp data)))

theorem direct_canonical (h : Γ ⊢[PRAAx] X.basicLevels Y v m N read test) :
    Γ ⊢[PRAAx] X.canonical.directLevels Y.canonical v m N read test := by
  dsimp only [directLevels]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,cmp,data⟩
  have left := X.canonical_tests hx
  have right := Y.canonical_tests hy
  exact .andI left.andE₁ (.andI right.andE₁ (.andI same (.andI cmp
    (.andI data (.andI left.andE₂ right.andE₂)))))

#print axioms required_of_live
#print axioms canonical_tests
#print axioms basic_of_direct
#print axioms direct_canonical

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LevelModel
