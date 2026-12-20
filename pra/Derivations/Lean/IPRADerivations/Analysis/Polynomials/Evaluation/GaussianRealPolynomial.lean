import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Gamma.Names.Symmetry.GaussianGammaRealValues
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! Project the actual Horner coefficient buffer to the real axis.
At a real vertex, evaluation of the projected buffer is the real
projection of the original complex polynomial value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents)
open GaussianGammaRealValues (projection)
open GaussianRationalHorner
  (canonical canonical_unique evaluate horner horner_zero horner_succ ofGaussian_canonical qadd qmul qzero)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qzero_canonical)
open RationalGaussianEmbedding
  (axis axis_congr axis_zero canonical_axis_roundtrip embed embed_add embed_axis embed_canonical
    embed_from_representation embed_multiply embed_negative)
open RationalGaussianRealPart (embed_congr real_add real_product)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projection_add (q r : PTm n) :
    Γ ⊢[PRAAx] projection (qadd q r) ≐ qadd (projection q) (projection r) :=
  (embed_congr (real_add q r)).eqTrans (embed_add _ _)

theorem projection_sub (q r : PTm n) :
    Γ ⊢[PRAAx] projection (qsub q r) ≐ qsub (projection q) (projection r) :=
  (projection_add q (qnegative r)).eqTrans
    (qadd_congr (.eqRefl _) ((embed_congr (fst_pair _ _)).eqTrans (embed_negative _)))

theorem projection_sub_congr_right (q : PTm n) {r s : PTm n}
    (h : Γ ⊢[PRAAx] projection r ≐ projection s) :
    Γ ⊢[PRAAx] projection (qsub q r) ≐ projection (qsub q s) :=
  (projection_sub q r).eqTrans ((qsub_congr (.eqRefl _) h).eqTrans (projection_sub q s).eqSymm)

theorem projection_mul_axis (q z : PTm n) (hc : Γ ⊢[PRAAx] canonical z) (ha : Γ ⊢[PRAAx] axis z) :
    Γ ⊢[PRAAx] projection (qmul q z) ≐ qmul (projection q) z := by
  have hz := canonical_axis_roundtrip z hc ha
  exact (embed_congr (congrFst (qmul_congr (.eqRefl _) hz.eqSymm))).eqTrans
    ((embed_congr (real_product q (fstT z))).eqTrans
      ((embed_multiply _ _).eqTrans (qmul_congr (.eqRefl _) hz)))

theorem projection_mul_axis_congr_left {q r z : PTm n}
    (hc : Γ ⊢[PRAAx] canonical z) (ha : Γ ⊢[PRAAx] axis z)
    (h : Γ ⊢[PRAAx] projection q ≐ projection r) :
    Γ ⊢[PRAAx] projection (qmul q z) ≐ projection (qmul r z) :=
  (projection_mul_axis q z hc ha).eqTrans
    ((qmul_congr h (.eqRefl z)).eqTrans (projection_mul_axis r z hc ha).eqSymm)

theorem radius_axis (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] axis (radiusPoint A D) := by
  let z := normalize (ZT.ofNat A) D
  have read : Γ ⊢[PRAAx] embed z ≐ radiusPoint A D :=
    canonical_unique _ _ (radiusNumerator A) D (embed_canonical _) (ofGaussian_canonical _ _ hD) hD
      (embed_from_representation z _ D (normalize_preserves_value _ _ hD)) (radius_represents A D hD)
  exact axis_congr read (embed_axis z)

private def coefficientBody : PTm 2 := projection (entry (var 1) (var 0))

def coefficients (C : PTm n) : PTm n := sequence coefficientBody (length C) C
ipra_subst coefficients

theorem coefficients_length (C : PTm n) :
    Γ ⊢[PRAAx] length (coefficients C) ≐ length C := sequence_length _ _ _

theorem coefficient_at (C i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length C)) :
    Γ ⊢[PRAAx] entry (coefficients C) i ≐ projection (entry C i) := by
  simpa [coefficients, coefficientBody, inst2] using sequence_decode coefficientBody hi

private theorem horner_projection (C z k : PTm n) (hc : Γ ⊢[PRAAx] canonical z) (ha : Γ ⊢[PRAAx] axis z)
    (hk : Γ ⊢[PRAAx] le k (length C)) :
    Γ ⊢[PRAAx] projection (horner C z k) ≐ horner (coefficients C) z k := by
  let P : Fm PTm (n+1) := projection (horner (Syn.shift C) (Syn.shift z) (var 0)) ≐
    horner (coefficients (Syn.shift C)) (Syn.shift z) (var 0)
  ipra_qfind_upto k with P [P]
  · exact (embed_congr (congrFst (horner_zero C z))).eqTrans
      ((canonical_axis_roundtrip qzero qzero_canonical axis_zero).eqTrans (horner_zero _ z).eqSymm)
  · ipra_step [ih, hi] with [hc,ha,hk] using [P]
    let i : PTm (n+1) := var 0
    let C' := Syn.shift C
    let z' := Syn.shift z
    have next := (embed_congr (congrFst (horner_succ C' z' i))).eqTrans
      ((projection_add _ _).eqTrans (qadd_congr
        ((projection_mul_axis (horner C' z' i) z' hc ha).eqTrans (qmul_congr ih (.eqRefl z')))
        (coefficient_at C' i (lt_of_lt_of_le hi hk)).eqSymm))
    exact next.eqTrans (horner_succ _ _ _).eqSymm

/-- Compare the full literal buffers, at the same real input. -/
theorem evaluate_projection (C z : PTm n) (hc : Γ ⊢[PRAAx] canonical z) (ha : Γ ⊢[PRAAx] axis z) :
    Γ ⊢[PRAAx] projection (evaluate C z) ≐ evaluate (coefficients C) z :=
  (horner_projection C z (length C) hc ha (le_refl _)).eqTrans
    (congrAp3 GaussianRationalHorner.hornerF (coefficients_length C).eqSymm (.eqRefl _) (.eqRefl _))

theorem evaluate_at_real_vertex (C j Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] projection (evaluate C (radiusPoint j Q)) ≐ evaluate (coefficients C) (radiusPoint j Q) :=
  evaluate_projection C (radiusPoint j Q) (ofGaussian_canonical _ _ hQ) (radius_axis j Q hQ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealPolynomial
