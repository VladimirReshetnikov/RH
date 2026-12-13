import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourcePositive

/-! An integer comparison of the scaled value costs only linear
precision in the original spacing. Multiplication by the p-free
cofactor does not increase the denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalGeneratorHankel (images)
open TerminalLatticeMixed (orbit action coordinates matched joint_error joint exactMoment height numerical)
open TerminalLatticeCyclic (moments subst_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeMixed (requestAt subst_requestAt subst_numerical testedTable
  samples samples_of_table)

open TerminalLatticeMixed (spacing cofactor scaled charged localRow price sampleAt subst_sampleAt)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalSupMetric (denominatorOf)
open TerminalLatticeJoint (charged_target)

open TerminalLatticeChart (nearInteger)
open RationalArithmetic (multiply multiply_guard)
open RationalIntegerNormalization (normalize normalize_unit_denominator)
open TerminalLatticeMixed (weightAt)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open private integral_factor from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing

def linearGap (R : PTm n) := (one+one)*succ R
ipra_subst linearGap

theorem linear_paid (R : PTm n) (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (linearGap R) (tolerance R) := by
  refine mul_le_mul_left _ (Order.succ_le_succ ?_)
  exact le_congr (one_mul _) (by ipra_ring)
    (mul_le_mul_right R hr)

theorem integer_gap (x R : PTm n)
    (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (d : Γ ⊢[PRAAx] le (denominatorOf x) R)
    (w : Γ ⊢[PRAAx] nearInteger (embed x) (succ R)) :
    Γ ⊢[PRAAx] denominatorOf x ≐ one := by
  unfold nearInteger at w
  ipra_obtain h := w with [hx,d]
  let a : ZT (n+1) := ⟨fstT (var 0),sndT (var 0)⟩
  ipra_scope i sh Δ
  have u := normalize_unit_denominator (Γ := Δ) a
  have e := TerminalLatticeMixed.unique _ _ _ _ hx (RationalNormalForm.normalize_well_formed a one (le_refl _)) h
    (Order.succ_le_succ (le_congr (.eqRefl _) (by ipra_ring)
      (Common.mul_le_mul (le_refl one) (Common.mul_le_mul d (le_congr u.eqSymm (.eqRefl _) (le_refl one))))))
  exact (congrSucc (congrSnd e)).eqTrans u

theorem linear_integer (x c j J z R D : PTm n)
    (hr : Γ ⊢[PRAAx] le (denominatorOf (charged c x j)) R)
    (hd : Γ ⊢[PRAAx] le (tolerance R) D)
    (e : Γ ⊢[PRAAx] distanceBounded (scaled J (embed (charged c x j))) z one D)
    (w : Γ ⊢[PRAAx] nearInteger z (linearGap R)) :
    Γ ⊢[PRAAx] denominatorOf (multiply (weightAt J c j) x) ≐ one := by
  have a := linear_paid _ (le_trans (RationalArgmin.denominator_positive _) hr)
  have h := Common.one_le_mul (Γ := Γ) _ _ (le_add_left one one) (Common.one_le_succ R)
  have q := TerminalLatticeMixed.closer _ _ one _ (Common.one_le_succ R)
    (distance_radius_mono_den h (le_trans a hd) e) w
  unfold scaled at q
  ipra_rw [← RationalGaussianEmbedding.embed_multiply (normalize (ZT.ofNat J) one) (charged c x j)] at q
  refine (congrSucc (congrSnd (RationalAlgebra.multiply_associative _ _ _))).eqTrans ?_
  exact integer_gap _ _ (multiply_guard _ _) (le_trans (integral_factor _ _ (normalize_unit_denominator _)) hr) q

#print axioms integer_gap
#print axioms linear_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
