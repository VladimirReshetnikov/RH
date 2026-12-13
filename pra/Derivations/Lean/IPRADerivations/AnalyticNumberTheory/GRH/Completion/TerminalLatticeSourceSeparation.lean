import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedProbes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceWindow

/-! Recover a local rational integer from a test on an approximate
complex value multiplied by the p-free part of the spacing. Both
the measured sum and the exact value have error allowance 1/D. -/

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

open TerminalLatticeMixed (spacing cofactor scaled charged enough weightAt factored)
open TerminalLatticeChart (nearInteger)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (denominatorOf)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open Valuation (pw_val_pos cof_eq_succ_pred cof_not_dvd)
open RationalGaussianEmbedding (embed_canonical embed_multiply)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)

def spacingGap (R : PTm n) := succ ((zero + one)*(R*R))
def tolerance (R : PTm n) := (one+one)*spacingGap R
ipra_subst spacingGap
ipra_subst tolerance

theorem shrink (z d D : PTm n) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] le d D)
    (w : Γ ⊢[PRAAx] nearInteger z D) : Γ ⊢[PRAAx] nearInteger z d := by
  unfold nearInteger at w
  ipra_obtain a := w with [hd,h]
  have b := distance_radius_mono_den hd h a
  refine .exI (var 0) ?_
  simpa [one,ZT.subst] using b

theorem unscale (p x y R D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (hr : Γ ⊢[PRAAx] le (denominatorOf x) R) (h : Γ ⊢[PRAAx] le (tolerance R) D)
    (e : Γ ⊢[PRAAx] distanceBounded (scaled (cofactor p R) (embed x)) y one D)
    (w : Γ ⊢[PRAAx] nearInteger y D) : Γ ⊢[PRAAx] integral p x := by
  have r := Common.pos_of_one_le (le_trans (RationalArgmin.denominator_positive x) hr)
  have d : Γ ⊢[PRAAx] le one (spacingGap R) := Common.one_le_succ _
  have t := Common.one_le_mul _ _ (le_add_left one one) d
  have f := TerminalLatticeMixed.closer _ _ one _ d (distance_radius_mono_den t h e) (shrink _ _ _ t h w)
  have a := TerminalLatticeMixed.from_integer _ _ _ _ _ hp (Common.one_le_of_pos (cof_eq_succ_pred hp.andE₁ r))
    (cof_not_dvd hp.andE₁ r) (Division.quo_le_self (pw_val_pos hp.andE₁)) d (embed_canonical x) f
  exact TerminalLatticeMixed.integral_of_nearby _ _ _ _ _ _ hx hr
    (GaussianRationalPowerDifference.distance_refl_zero _ _ d) (le_refl _) a

theorem shared_error (J c G m B i j x D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] distanceBounded (TerminalLatticeMixed.shared G m B i j) (embed x) one (enough (weightAt J c j) D)) :
    Γ ⊢[PRAAx] distanceBounded (scaled J (embed (charged c x j)))
      (scaled J (joint B (coordinates c G m B) m i j)) one D := by
  have t := Common.one_le_mul _ _ (Common.one_le_succ (TerminalLatticeMixed.scalar (weightAt J c j))) hd
  have a := TerminalLatticeMixed.multiply_error _ _ _ _ _ _ t (TerminalLatticeMixed.bound (weightAt J c j)) e
  have z : Γ ⊢[PRAAx] GaussianRationalHorner.qmul (embed (weightAt J c j)) (embed x) ≐
      scaled J (embed (charged c x j)) :=
    (qmul_congr (embed_multiply _ _) (.eqRefl _)).eqTrans
      ((qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (embed_multiply _ _).eqSymm))
  exact distance_symmetric _ _ _ _ hd
    (distance_congr (factored _ _ _ _ _ _ _).eqSymm z (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ _ _ t hd (by ipra_le sl (zero_le D)) a))

#print axioms unscale
#print axioms shared_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
