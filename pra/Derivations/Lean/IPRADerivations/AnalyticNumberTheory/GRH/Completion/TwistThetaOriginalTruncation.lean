import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCandidateReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAmplitudes
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareCutoff
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-! The literal named Gaussian coefficient rows admit a finite
reciprocal-square truncation bound at every detector node. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open AbsDiff (absd_le)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_same)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open JacobiCharacter (positive negative parts_bounded)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaCandidateReadback (primeCharacter primeThetaBody prime_body_at)
open TwistThetaOriginalCoefficients (originalBody originalData original_weight_bound subst_originalData)
open TwistThetaPairNorm (signed_point_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def thetaSum (f : PTm 2) (N q U V j p x z : PTm n) : PTm n :=
  sum (primeThetaBody (originalBody f)) N (pairT q (originalData U V j p x z))

ipra_subst thetaSum [GaussianRationalFiniteSum.subst_sum, subst_originalData]

private theorem character_unit (q a : PTm n) : Γ ⊢[PRAAx] bounded (primeCharacter q a) one one := by
  have parts := parts_bounded (Γ := Γ) q a
  exact bounded_radius_mono_same (le_refl one)
    (absd_le (by ipra_le! with [parts.andE₁]) (by ipra_le! with [parts.andE₂]))
    (signed_point_bound (positive q a) (negative q a))

/-- The observed original prime coefficient, including its actual Jacobi
sign, is bounded by (V^2/(U^2(i+1)^2)). -/
theorem prime_row_inverse_square (f : PTm 2) (i q U V j p x z : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (amplitude : Γ ⊢[PRAAx] bounded (inst2 f i x) one one) :
    Γ ⊢[PRAAx] bounded (inst2 (primeThetaBody (originalBody f)) i (pairT q (originalData U V j p x z)))
      (V*V) (U*U*(succ i*succ i)) := by
  ipra_rcases (original_weight_bound f i U V j p x z hV hj amplitude) as ⟨hD, _unit, inverse, sample⟩
  have denom : Γ ⊢[PRAAx] le one (U*U*(succ i*succ i)) := by ipra_pos with [hU]
  have gaussian := bounded_radius_mono _ _ _ _ _ hD denom (le_congr (by ipra_ring) (.eqRefl _) inverse) sample
  have weight := bounded_product_one_right denom gaussian (character_unit q (succ i))
  exact bound_congr (prime_body_at (originalBody f) q (originalData U V j p x z) i).eqSymm
    (Common.mul_one_right (V*V)) (.eqRefl _) weight

/-- At the same time and coefficient clocks, adding any finite suffix
changes the literal prime theta sum by at most (V^2/(U^2 N)). -/
theorem cutoff_distance (f : PTm 2) (N L q U V j p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f (N+L) q U V j p x z) (thetaSum f N q U V j p x z)
      (V*V) (U*U*N) := by
  let g := primeThetaBody (originalBody f)
  let y := pairT q (originalData U V j p x z)
  have rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB g) N L (V*V) (U*U) (pairT N y) := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [hU, hV, hj, coef] using [y, subst_originalData, subst_unitAmplitudes]
    let a := Syn.shift N
    let b := Syn.shift L
    let i : PTm (n+1) := var 0
    have index : lt i b :: Γ.map Fm.shift ⊢[PRAAx] lt (a+i) (a+b) :=
      le_congr (add_succ a i) (.eqRefl _) (add_le_add_left a hi)
    have sample := prime_row_inverse_square f (a+i) (Syn.shift q) (Syn.shift U) (Syn.shift V)
      (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) hU hV hj
      (amplitude_at f (a+b) (Syn.shift x) (a+i) coef index)
    exact bound_congr (inst2_offB_pair g i a (pairT (Syn.shift q)
      (originalData (Syn.shift U) (Syn.shift V) (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z)))).eqSymm
      (.eqRefl _) (.eqRefl _) sample
  have hD : Γ ⊢[PRAAx] le one (U*U) := by ipra_pos with [hU]
  have tail := scaled_tail_bound_on (offB g) N L (V*V) (U*U) (pairT N y) hN hD rows
  have split := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) g N L y
  have read := (qsub_congr split (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB g) L (pairT N y)))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) tail

/-- On (u=U/V \ge 1/T), the cutoff bound is uniform across the
finite interval and independent of the appended length. -/
theorem cutoff_distance_at_scale (f : PTm 2) (N L q U V T j p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (hScale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f (N+L) q U V j p x z) (thetaSum f N q U V j p x z)
      (T*T) N := by
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV hScale)) (.eqRefl (T*U)))
  have hD : Γ ⊢[PRAAx] le one (U*U*N) := by ipra_pos with [hU, hN]
  have pay : Γ ⊢[PRAAx] le ((V*V)*N) ((T*T)*(U*U*N)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right N (Common.mul_le_mul hScale hScale))
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ hD hN pay
    (cutoff_distance f N L q U V j p x z hN hU hV hj coef)

#print axioms cutoff_distance
#print axioms cutoff_distance_at_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalTruncation
