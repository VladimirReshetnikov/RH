import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCalibratedLevel
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDiagram

/-! # Reading a calibrated chain at a prime

The class metric H starts the chain and B gives the starting metrics
for the separate steps. The chain coefficient depends on the level
factor Z and the strict triangle C. The relative volume also involves
the common step factor q and the determinants of the operators S. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalChainVolume (value_volume)
open RationalDivision (divide divide_rationalEq_congr)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftChainExchange (corner detBody triangleRegular triProd)
open RationalLiftChainExchange renaming inst1 → readAt
open RationalMatrixAlgebra (identityMat)
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular)
open RationalPulledMetric (calibrated calibrated_amount commuting level_tests level_scalar
  levelAmount level_amount)
open RationalScalarDeterminantGaussianEmbedding (determinant)

structure LevelModel where
  S : PTm 2
  C : PTm 3
  d : PTm 1
  H : PTm 1
  A : PTm 2
  B : PTm 2
  q : PTm 1
  Z : PTm 1
  key : PTm 2

namespace LevelModel

variable {Δ : List (Fm PTm 2)} {v m : PTm 1} (X : LevelModel)

def fiber : Fiber :=
  ⟨calibrated X.S (multiply (corner X.Z) X.C) X.d X.H X.A X.B X.q,
    identityMat (readAt X.d X.key),scalarOne,X.key⟩

def scalar (m : PTm 1) := multiply (readAt X.Z X.key) (triProd X.C zero (Syn.shift m) X.key)

def amount (m : PTm 1) := levelAmount X.S X.C X.d X.q X.Z (Syn.shift m) X.key

def conditions (v m : PTm 1) :=
  let b := readAt X.d X.key
  let n := Syn.shift m
  b ≐ Syn.shift v ⋏ commuting X.S X.d n X.key ⋏
    nonzero (determinant (readAt X.H X.key) b) ⋏ regular X.A n X.key ⋏
    regular (detBody X.B X.d) n X.key ⋏ nonzero (readAt X.Z X.key) ⋏
    triangleRegular X.C n X.key

theorem tests (h : Δ ⊢[PRAAx] X.conditions v m) :
    Δ ⊢[PRAAx] X.fiber.tests v m := by
  dsimp only [conditions] at h
  ipra_rcases h as ⟨dim,comm,metric,ha,hb,hz,hc⟩
  exact .andI dim (level_tests X.q comm metric ha hb hz hc).andE₂

theorem scalar_read (hm : Δ ⊢[PRAAx] le two (Syn.shift m)) :
    Δ ⊢[PRAAx] rationalEq (X.fiber.chain m).c (X.scalar m) :=
  level_scalar X.Z X.C X.key hm

theorem amount_read (hm : Δ ⊢[PRAAx] le two (Syn.shift m))
    (h : Δ ⊢[PRAAx] X.conditions v m) :
    Δ ⊢[PRAAx] rationalEq (X.fiber.chain m).Z (X.amount m) := by
  have e := calibrated_amount X.A X.B (multiply (corner X.Z) X.C) X.q
    h.andE₂.andE₁ h.andE₂.andE₂.andE₁
  exact RationalDivision.rationalEq_trans e (RationalDivision.rationalEq_of_eq
    (level_amount X.S X.C X.d X.q X.Z X.key hm))

variable {X Y : LevelModel}

theorem scalar_ratio (hm : Δ ⊢[PRAAx] le two (Syn.shift m))
    (hy : Δ ⊢[PRAAx] Y.conditions v m) :
    Δ ⊢[PRAAx] divide (X.fiber.chain m).c (Y.fiber.chain m).c ≐
      divide (X.scalar m) (Y.scalar m) :=
  divide_rationalEq_congr (Y.fiber.diagram.factorization (Y.tests hy)).andE₂.andE₁
    (X.scalar_read hm) (Y.scalar_read hm)

theorem amount_ratio (hp : Δ ⊢[PRAAx] prime (var 0)) (hm : Δ ⊢[PRAAx] le two (Syn.shift m))
    (hx : Δ ⊢[PRAAx] X.conditions v m) (hy : Δ ⊢[PRAAx] Y.conditions v m)
    (reg : Δ ⊢[PRAAx] regular Y.fiber.diagram.D (Syn.shift m) Y.key) :
    Δ ⊢[PRAAx] divide (X.fiber.chain m).Z (Y.fiber.chain m).Z ≐
      divide (X.amount m) (Y.amount m) := by
  have t := Fiber.reads (Y.tests hy) reg
  have b := value_volume hp t.andE₁ t.andE₂.andE₁ t.andE₂.andE₂.andE₁ t.andE₂.andE₂.andE₂
  exact divide_rationalEq_congr b.andE₁ (X.amount_read hm hx) (Y.amount_read hm hy)

#print axioms tests
#print axioms scalar_read
#print axioms amount_read
#print axioms scalar_ratio
#print axioms amount_ratio

end LevelModel
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
