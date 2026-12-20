import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorFlatNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity

/-! Any contiguous subinterval of the actual fine detector samples
keeps the full detector's scalar upper bound. Including the paid
root error changes that bound by at most 32/H. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorNormSegment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianRationalHorner (qmul)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalAlgebra (add_congr multiply_add multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr eq_le transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (embed embed_multiply rational_equal_of_embed)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalNonnegativeFiniteSums (segment_le)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalSumAdditivity (addedBody sum_additive)
open RationalSumConstants (constantBody sum_constant)
open TwistThetaDetectorFlatNorm (flat_integral_readback)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open GaussianWeightedNormRoots (bracket)
open TwistThetaRefinedGridQuadrature (refinedGrid)
open TwistThetaRefinedPanelQuadrature (fineBody fine_value_at refinementData subst_refinementData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (f : PTm 2) : PTm 2 := addedBody (offB (fineBody f)) constantBody

def packet (N prime K T R j p x z H a : PTm n) : PTm n :=
  pairT (pairT a (refinementData N prime K (T*K) R j p x z H)) (fraction two H)

/-- The exact padded sum on a fine detector subinterval. -/
def integral (f : PTm 2) (N prime K T R j p x z H a L : PTm n) : PTm n :=
  multiply (fraction one ((T*K)*R)) (RationalFiniteSum.sum (body f) L (packet N prime K T R j p x z H a))

private theorem flat_lower_nonnegative (f : PTm 2) (N prime K T R j p x z H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] nonnegativeRows (fineBody f) (R*panelCount K T) (refinementData N prime K (T*K) R j p x z H) := by
  unfold nonnegativeRows
  ipra_enter [_hi] with [hK, hR, hH] using [subst_panelCount, subst_refinementData]
  let sh (v : PTm n) := Syn.shift v
  let s := sh K*sh R+var 0
  let V := (sh T*sh K)*sh R
  let Δ := lt (var 0) (sh R*panelCount (sh K) (sh T)) :: Γ.map Fm.shift
  have ha : Δ ⊢[PRAAx] le one s :=
    le_trans (GaussianRationalHorner.positive_product (sh K) (sh R) hK hR) (le_add_right (sh K*sh R) (var 0))
  have sign := (bracket (TwistThetaOriginalTruncation.thetaSum f (sh N) (succ (sh prime)) s V
    (sh j) (sh p) (sh x) (sh z)) V s (sh H) ha hH).andE₁
  exact rationalLE_congr (.eqRefl _) (fine_value_at f (var 0) (sh N) (sh prime)
    (sh K) (sh T*sh K) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)).eqSymm sign

/-- The positive fine-grid majorant admits both an arbitrary start
address and an arbitrary count within the detector interval. -/
theorem integral_le (f : PTm 2) (N prime K T R j p x z H a L : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R)
    (hH : Γ ⊢[PRAAx] le one H) (inside : Γ ⊢[PRAAx] le (a+L) (R*panelCount K T)) :
    Γ ⊢[PRAAx] rationalLE (integral f N prime K T R j p x z H a L)
      (add (refinedGrid f N prime K T R j p x z H) (fraction (num 32) H)) := by
  let M := (T*K)*R
  let Q := R*panelCount K T
  let d := refinementData N prime K (T*K) R j p x z H
  let w := fraction one M
  let e := fraction two H
  let u := RationalFiniteSum.sum (offB (fineBody f)) L (pairT a d)
  let v := RationalFiniteSum.sum (fineBody f) Q d
  let grid := refinedGrid f N prime K T R j p x z H
  have hM : Γ ⊢[PRAAx] le one M := by ipra_pos with [hT, hK, hR] using [M]
  have hMH : Γ ⊢[PRAAx] le one (M*H) := by ipra_pos with [hM, hH]
  have cap := segment_le (fineBody f) a L Q d inside (flat_lower_nonnegative f N prime K T R j p x z H hK hR hH)
  have gridRead : Γ ⊢[PRAAx] embed (multiply w v) ≐ embed grid := by
    have axis := qmul_congr (fraction_embedding one M hM).eqSymm (embed_sum (fineBody f) Q d).eqSymm
    have flat := GaussianRationalFiniteSum.sum_multiply (Γ := Γ) (embedBody (fineBody f))
      (GaussianPositiveRationalLogarithm.fraction one M) Q d
    exact (embed_multiply w v).eqTrans (axis.eqSymm.eqTrans
      (flat.eqSymm.eqTrans (flat_integral_readback f N prime K T R j p x z H hM)))
  have scaleSign := nonnegative_of_representation w _ _ hM (fraction_represents _ _ hM)
  have base := transitive (multiply_monotone w u v scaleSign cap)
    (eq_le (rational_equal_of_embed (multiply w v) grid gridRead))
  have length : Γ ⊢[PRAAx] le L (num 16*M) := by
    have localCount := mul_le_mul_left R (mul_le_mul_right K (Common.monus_le_self (Γ := Γ) (num 16*T) one))
    have span : Γ ⊢[PRAAx] le L (a+L) := by ipra_le!
    exact le_trans (le_trans span inside)
      (le_congr (.eqRefl _) (by dsimp only [M]; ipra_ring) localCount)
  have readPad : Γ ⊢[PRAAx] multiply w (RationalFiniteSum.sum constantBody L e) ≐ fraction (two*L) (M*H) :=
    (multiply_congr (.eqRefl w) ((sum_constant L e (RationalNormalForm.normalize_well_formed _ _ hH)).eqTrans
      ((fraction_multiply two H L one hH (le_refl one)).eqTrans (fraction_congr (.eqRefl _) (Common.mul_one_right H))))).eqTrans
      ((fraction_multiply one M (two*L) H hM hH).eqTrans (fraction_congr (one_mul _) (.eqRefl _)))
  have pad := fraction_order (two*L) (M*H) (num 32) H hMH hH
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*H) length))
  have read := (multiply_congr (.eqRefl w) (sum_additive (offB (fineBody f)) constantBody L (pairT a d) e)).eqTrans
    ((multiply_add w u (RationalFiniteSum.sum constantBody L e)).eqTrans (add_congr (.eqRefl _) readPad))
  exact rationalLE_congr read.eqSymm (.eqRefl _) (add_monotone _ _ _ _ base pad)

/-- The scalar segment is the complex positive-axis fold of the very
same padded row body, with the common time step inserted once. -/
theorem gaussian_integral_readback (f : PTm 2) (N prime K T R j p x z H a L : PTm n)
    (hM : Γ ⊢[PRAAx] le one ((T*K)*R)) :
    Γ ⊢[PRAAx] qmul (GaussianPositiveRationalLogarithm.fraction one ((T*K)*R))
      (GaussianRationalFiniteSum.sum (embedBody (body f)) L (packet N prime K T R j p x z H a)) ≐
      embed (integral f N prime K T R j p x z H a L) :=
  (qmul_congr (fraction_embedding one ((T*K)*R) hM).eqSymm
    (embed_sum (body f) L (packet N prime K T R j p x z H a)).eqSymm).eqTrans (embed_multiply _ _).eqSymm

#print axioms integral_le
#print axioms gaussian_integral_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorNormSegment
