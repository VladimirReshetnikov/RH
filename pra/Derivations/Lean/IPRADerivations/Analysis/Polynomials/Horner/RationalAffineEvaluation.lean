import IPRADerivations.Analysis.Polynomials.Horner.RationalConstantEvaluation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianImaginaryBranch

/-! # Rational coefficient lists for the two embeddings of a Gaussian scalar

Given a polynomial J representing the imaginary unit, store Im(z) J + Re(z)
at the declared width of J. The same list evaluates at either embedding.
Scaling reads only the specified prefix, even for a longer input list. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianImaginaryBranch (interpolate)
open GaussianRationalHorner (qmul hornerF horner_congr_entries)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalArithmetic (multiply add)
open RationalGaussianEmbedding (embed embed_congr embed_multiply embed_add scalarZero embed_zero
  coordinates_bound)
open RationalPolynomialBuffersGaussianEmbedding (scaleBody scale_body_at added added_length added_lookup
  subst_added pad_lookup pad_coefficient_after pad_coefficient_before embeddedEntries)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embedded_entries_to_codes)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i m z J A D H : PTm n}

/-- Scaling with a declared width, matching the convention of `value`. -/
def scaleRow (s J m : PTm n) := sequence scaleBody m (pairT s J)

def affine (z J m : PTm n) :=
  added (scaleRow (sndT z) J m) (constantRow (fstT z) m) m

ipra_subst scaleRow
ipra_subst affine [subst_added,subst_scaleRow,subst_constantRow]

theorem scaleRow_length (s J m : PTm n) :
    Γ ⊢[PRAAx] length (scaleRow s J m) ≐ m := sequence_length _ _ _

theorem scaleRow_at (s J : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (scaleRow s J m) i ≐ multiply s (entry J i) :=
  (sequence_decode scaleBody hi).eqTrans (scale_body_at J s i)

theorem scaleRow_value (s J m u : PTm n) :
    Γ ⊢[PRAAx] value (scaleRow s J m) m u ≐ qmul (embed s) (value J m u) := by
  let C := coefficients J m
  let G := GaussianRationalCoefficientScaling.scaled C (embed s)
  have len : Γ ⊢[PRAAx] length G ≐ m :=
    (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans (coefficients_length _ _)
  have maps : Γ ⊢[PRAAx] embeddedEntries (scaleRow s J m) G m := by
    unfold embeddedEntries
    ipra_enter [hi] using [G,C,subst_scaleRow,GaussianRationalCoefficientScaling.subst_scaled,
      RationalPolynomialGaussianEmbedding.subst_coefficients,RationalGaussianEmbedding.subst_embed]
    ipra_scope i sh Δ shifting [s,J,m]
    have pos := lt_congr (.eqRefl _) (coefficients_length J' m').eqSymm hi
    exact ipra_chain [embed_congr (scaleRow_at s' J' hi), embed_multiply _ _,
      qmul_congr (.eqRefl _) (coefficient_lookup J' m' i hi).eqSymm,
      ← GaussianRationalCoefficientScaling.scaled_lookup _ _ _ pos]
  let P := scaleRow s J m
  have e := horner_congr_entries _ G u m m (embedded_entries_to_codes _ _ _ maps) (le_refl m)
  exact ipra_chain [congrAp3 hornerF (coefficients_length P m) (.eqRefl _) (.eqRefl _),
    e,congrAp3 hornerF len.eqSymm (.eqRefl G) (.eqRefl u),
    GaussianRationalCoefficientScaling.evaluation_linearity C (embed s) u]

theorem affine_length (z J m : PTm n) : Γ ⊢[PRAAx] length (affine z J m) ≐ m :=
  added_length _ _ _

theorem affine_at (z J : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (affine z J m) i ≐
      add (multiply (sndT z) (entry J i)) (entry (constantRow (fstT z) m) i) :=
  (added_lookup _ _ _ i hi).eqTrans (RationalAlgebra.add_congr (scaleRow_at _ _ hi) (.eqRefl _))

theorem affine_value (z J u : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] value (affine z J m) m u ≐ interpolate z (value J m u) := by
  have add_value (P Q : PTm n) :
      Γ ⊢[PRAAx] value (added P Q m) m u ≐
        GaussianRationalHorner.qadd (value P m u) (value Q m u) := by
    ipra_rw [Common.pos_of_one_le hm] using [subst_added,subst_value]
    exact RationalPolynomialDot.add _ _ _ _
  exact (add_value _ _).eqTrans
    (qadd_congr (scaleRow_value _ _ _ _) (constant_value _ _ _ hm))

theorem constant_cases (a : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (constantRow a m) i ≐ scalarZero ⋎ entry (constantRow a m) i ≐ a := by
  have hm := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have size : Γ ⊢[PRAAx] pred m + length (singleton a) ≐ m :=
    ipra_chain [congrAdd (.eqRefl _) (singleton_length a), ← succ_eq_add_one _, ← hm]
  have e := pad_lookup (singleton a) (pred m) i (lt_congr (.eqRefl _) size.eqSymm hi)
  have le := Common.le_of_lt_succ (lt_congr (.eqRefl _) hm hi)
  ipra_cases lt_or_le i (pred m) as [before,after] with [e,le]
  · exact .orI₁ (e.eqTrans (pad_coefficient_before _ _ _ before))
  · exact .orI₂ (ipra_chain [e,pad_coefficient_after _ _ _ after,
      entry_congr (.eqRefl _) le,singleton_lookup a])

theorem affine_bound (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z A D) (hj : Γ ⊢[PRAAx] bounded (embed (entry J i)) H one) :
    Γ ⊢[PRAAx] bounded (embed (entry (affine z J m) i)) (A*H+A) D := by
  have p := coordinates_bound hd hz
  have c : Γ ⊢[PRAAx] bounded (embed (entry (constantRow (fstT z) m) i)) A D := by
    ipra_cases (constant_cases (fstT z) hi) as [e,e] with [hd,p]
    · exact bound_congr ((embed_congr e).eqTrans embed_zero).eqSymm (.eqRefl _) (.eqRefl _)
        (MetricTactics.bounded_of_distance_zero hd (MetricTactics.distance_refl hd))
    · exact bound_congr (embed_congr e).eqSymm (.eqRefl _) (.eqRefl _) p.andE₁
  have eq := (embed_congr (affine_at z J hi)).eqTrans ((embed_add _ _).eqTrans
    (qadd_congr (embed_multiply _ _) (.eqRefl _)))
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hd (bounded_product_one_right hd p.andE₂ hj) c)

#print axioms subst_scaleRow
#print axioms subst_affine
#print axioms scaleRow_length
#print axioms scaleRow_at
#print axioms scaleRow_value
#print axioms affine_length
#print axioms affine_at
#print axioms affine_value
#print axioms constant_cases
#print axioms affine_bound

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
