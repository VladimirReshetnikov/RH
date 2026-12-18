import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCalibratedLevel

/-! # Calibrated step determinants without auxiliary metrics

The determinant of the comparison, divided by the initial determinant,
is exactly (Aᵢ q)^d det Sᵢ. Thus one can test regularity before choosing
the initial forms, and the identity form always suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalChainVolume (relativeBody inst2_relativeBody normalized_determinant)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalLiftChainExchange (detBody inst2_detBody)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (determinant_scaleMat)
open RationalMatrixAlgebra (identityMat subst_identityMat determinant_identityMat matEq_refl)
open RationalPrimeValuation (nonzero subst_nonzero value_multiply value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq value_one)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A S B : PTm 2} {d q : PTm 1} {i m x : PTm n}

def scaledDet (A S : PTm 2) (d q : PTm 1) :=
  multiply (power (multiply A (common q)) (common d)) (detBody S d)

theorem scaledDet_at (A S : PTm 2) (d q : PTm 1) (i x : PTm n) :
    inst2 (scaledDet A S d q) i x =
      multiply (power (multiply (inst2 A i x) (readAt q x)) (readAt d x))
        (inst2 (detBody S d) i x) := by
  simp only [scaledDet,common,inst2,subst_multiply,subst_power,subst_readAt,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem relative_scaled (A S : PTm 2) (q : PTm 1)
    (hb : Γ ⊢[PRAAx] nonzero (inst2 (detBody B d) i x)) :
    Γ ⊢[PRAAx] rationalEq (inst2 (relativeBody (comparison A S B d q) B d) i x)
      (inst2 (scaledDet A S d q) i x) := by
  rw [inst2_relativeBody,comparison_at,scaledDet_at,inst2_detBody]
  rw [inst2_detBody] at hb
  exact rationalEq_trans (normalized_determinant hb (matEq_refl _ _ _)) (determinant_scaleMat _ _ _)

theorem regular_scaled (ha : Γ ⊢[PRAAx] regular A m x) (hq : Γ ⊢[PRAAx] nonzero (readAt q x))
    (hs : Γ ⊢[PRAAx] regular (detBody S d) m x) :
    Γ ⊢[PRAAx] regular (scaledDet A S d q) m x := by
  unfold regular
  ipra_enter [hi] with [hq] using [subst_nonzero,subst_readAt]
  rw [scaledDet_at]
  exact (value_multiply two _ _ prime_two (value_power two _ _ prime_two
    (value_multiply two _ _ prime_two (ha.allOpen.wk.impE hi) hq).andE₁).andE₁
      (hs.allOpen.wk.impE hi)).andE₁

theorem regular_relative (A S : PTm 2) (q : PTm 1)
    (hb : Γ ⊢[PRAAx] regular (detBody B d) m x) :
    (Γ ⊢[PRAAx] regular (relativeBody (comparison A S B d q) B d) m x) ↔
    (Γ ⊢[PRAAx] regular (scaledDet A S d q) m x) := by
  constructor
  · intro h
    unfold regular
    ipra_enter [hi]
    exact nonzero_of_rationalEq (h.allOpen.wk.impE hi)
      (rationalEq_symm (relative_scaled A S q (hb.allOpen.wk.impE hi)))
  · intro h
    unfold regular
    ipra_enter [hi]
    exact nonzero_of_rationalEq (h.allOpen.wk.impE hi)
      (relative_scaled A S q (hb.allOpen.wk.impE hi))

theorem identity_live (d : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] nonzero (determinant (readAt (identityMat d) x) (readAt d x)) := by
  rw [show readAt (identityMat d) x = identityMat (readAt d x) from subst_identityMat _ _]
  exact nonzero_of_rationalEq (value_one two prime_two).andE₁ (determinant_identityMat _)

#print axioms relative_scaled
#print axioms regular_scaled
#print axioms regular_relative
#print axioms identity_live

end LeanProofs.IPRA.Analysis.RationalPulledMetric
