import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceLinear

/-! Read the exact scaled target from ordinary signed rounding.
At the linear tolerance there is no choice of the integer witness. -/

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

open TerminalLatticeChart (nearInteger round_integer)
open TerminalTraceRounding (nearest)
open RationalIntegerNormalization (normalize normalize_integer integerCode normalize_unit_denominator)
open RationalArithmetic (multiply multiply_guard)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open TerminalLatticeMixed (weightAt)
open private integral_factor from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing

theorem rounded_exact (x z R D : PTm n)
    (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (d : Γ ⊢[PRAAx] le (denominatorOf x) R)
    (hd : Γ ⊢[PRAAx] le (tolerance R) D)
    (e : Γ ⊢[PRAAx] distanceBounded (embed x) z one D)
    (w : Γ ⊢[PRAAx] nearInteger z (linearGap R)) :
    Γ ⊢[PRAAx] x ≐ integerCode (nearest z) := by
  have hr := le_trans (RationalArgmin.denominator_positive _) d
  have h : Γ ⊢[PRAAx] le (num 4) (linearGap R) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (one+one) (Order.succ_le_succ hr))
  let a := nearest z
  have q := normalize_integer (Γ := Γ) a a one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))
  have u := normalize_unit_denominator (Γ := Γ) a
  have r := Common.one_le_mul (Γ := Γ) _ _ (le_add_left one one) (Common.one_le_succ R)
  have b := distance_triangle_same _ _ _ _ _ _ r
    (distance_radius_mono_den r (le_trans (linear_paid R hr) hd) e) (round_integer z _ h w)
  refine Prf.eqTrans ?_ q
  exact TerminalLatticeMixed.unique _ _ _ _ hx (RationalNormalForm.normalize_well_formed _ _ (le_refl _))
    (distance_congr (.eqRefl _) (embed_congr q.eqSymm) (.eqRefl _) (.eqRefl _) b)
    (lt_of_le_of_lt (mul_le_mul_left _ (Common.mul_le_mul d (le_congr u.eqSymm (.eqRefl _) (le_refl one))))
      (by unfold lt; ipra_le sl (zero_le one)))

theorem rounded_charge (x c j J z R D : PTm n)
    (hr : Γ ⊢[PRAAx] le (denominatorOf (charged c x j)) R)
    (hd : Γ ⊢[PRAAx] le (tolerance R) D)
    (e : Γ ⊢[PRAAx] distanceBounded (scaled J (embed (charged c x j))) z one D)
    (w : Γ ⊢[PRAAx] nearInteger z (linearGap R)) :
    Γ ⊢[PRAAx] multiply (weightAt J c j) x ≐ integerCode (nearest z) := by
  refine (RationalAlgebra.multiply_associative _ _ _).eqTrans ?_
  exact rounded_exact _ _ _ _ (multiply_guard _ _)
    (le_trans (integral_factor _ _ (normalize_unit_denominator _)) hr) hd
    (distance_congr (RationalGaussianEmbedding.embed_multiply _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) e) w

open TerminalLatticeMixed (multiplier factorAt)

def roundedReading (p c F G m i j r : PTm n) :=
  integerCode (nearest (scaled (multiplier p (action c (rows F m) G m) m j)
    (jointAt F c G m i j r)))

theorem rounded_cell (p c F G m L i j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] le (finiteCost p c F G m L) r)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j L)
    (s : Γ ⊢[PRAAx] coarseReading p c F G m j (observed F m r)) :
    Γ ⊢[PRAAx] multiply (factorAt p c (rows F m) G m j) (cell (targetTable F G m (succ L)) i j)
      ≐ roundedReading p c F G m i j r := by
  have w := certified_window _ _ _ _ _ _ _ _ _ hm int rank shape (rowMargin_pos _ _ _) hr
  have k := Order.succ_le_succ hj
  ipra_specialize w at j as num with [k] using [window,subst_rows]
  ipra_specialize num at i as e with [hi] using [numerical]
  unfold coarseReading at s
  ipra_specialize s at i as a with [hi] using [TerminalLatticeMixed.observed]
  let X := action c (rows F m) G m
  have h := price_paid p X m j one (succ L) k
  have hd := TerminalLatticeMixed.positive (Γ := Γ) (multiplier p X m j) m one _ (rowMargin_pos X m (succ L))
  have d := shared_error _ _ _ _ _ _ _ _ _ hd e
  refine rounded_charge _ _ _ _ _ _ _ ?_ h d a
  exact le_congr (congrSucc (congrSnd (charged_target _ _ _ _ _ _ _ _ hi k).eqSymm))
    (.eqRefl _) (TerminalLatticeMixed.spacing_bound _ _ _ _ hi)

#print axioms rounded_cell
#print axioms rounded_exact
#print axioms rounded_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
