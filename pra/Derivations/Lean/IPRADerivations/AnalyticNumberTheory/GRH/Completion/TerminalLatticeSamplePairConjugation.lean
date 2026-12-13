import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairDefect

/-! Conjugation through rational Horner evaluation and a quantitative
comparison at a single root. The substitution accuracy and the
monic division accuracy each account for half the final error. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalConjugation (point point_congr point_add point_mul point_zero point_embed
  point_distance point_involution_canonical subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (evaluate horner hornerF horner_succ horner_zero horner_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalMetric (bounded distanceBounded)
open RationalPolynomialGaussianEmbedding (coefficient_lookup coefficients_length)
open TerminalGeneratorReadback (value)
open TerminalLatticeSource (radius accuracy accuracy_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_value (P m z : PTm n) : Γ ⊢[PRAAx]
    point (value P m z) ≐ value P m (point z) := by
  have h (t : PTm n) (ht : Γ ⊢[PRAAx] le t m) : Γ ⊢[PRAAx]
      point (horner (coeffs P m) z t) ≐ horner (coeffs P m) (point z) t := by
    ipra_induct_upto t
    · exact (point_congr (horner_zero _ _)).eqTrans (point_zero.eqTrans (horner_zero _ _).eqSymm)
    · ipra_step [ih,hj] with [ht] using [subst_coeffs,subst_point,GaussianRationalHorner.subst_horner]
      have e := coefficient_lookup (Syn.shift P) _ _ (le_trans hj ht)
      exact (point_congr (horner_succ _ _ _)).eqTrans ((point_add _ _).eqTrans
        ((qadd_congr ((point_mul _ _).eqTrans (qmul_congr ih (.eqRefl _)))
          ((point_congr e).eqTrans ((point_embed _).eqTrans e.eqSymm))).eqTrans (horner_succ _ _ _).eqSymm))
  have len := coefficients_length (Γ := Γ) P m
  exact (point_congr (congrAp3 hornerF len (.eqRefl _) (.eqRefl _))).eqTrans
    ((h m (le_refl _)).eqTrans (congrAp3 hornerF len.eqSymm (.eqRefl _) (.eqRefl _)))

def demand (F P m R : PTm n) :=
  accuracy (coeffs P m) (one+radius F m) (R+R)

ipra_subst demand [subst_coeffs,TerminalLatticeSource.subst_accuracy]

theorem compare (F P m R x z : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z (radius F m) one)
    (near : Γ ⊢[PRAAx] distanceBounded (point x) z one (demand F P m R)) :
    Γ ⊢[PRAAx] distanceBounded (point (value P m x)) (value P m z) one (R+R) := by
  have h := le_trans hR (le_add_right R R)
  have d := accuracy_positive (coeffs P m) (one+radius F m) _ h
  have b := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) d near) hz
  exact distance_congr (point_value _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (TerminalLatticeSource.evaluation _ _ _ _ _ h b
      (GaussianCoefficientNameBounds.bounded_radius_mono_one (le_add_left _ one) hz) near)

theorem two_sides (P Q m z R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (e : Γ ⊢[PRAAx] distanceBounded (point (value Q m z)) (value P m z) one R) :
    Γ ⊢[PRAAx] distanceBounded (point (value P m z)) (value Q m z) one R :=
  distance_congr (.eqRefl _) (point_involution_canonical _ (horner_canonical _ _ _))
    (.eqRefl _) (.eqRefl _) (point_distance _ _ _ _ hR (distance_symmetric _ _ _ _ hR e))

theorem paired (F C P m u i R : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (succ (loss F C P m)*(R+R)) u) :
    let z := root F m u i
    (Γ ⊢[PRAAx] distanceBounded (point (value C m z)) z one (demand F P m R)) →
    (Γ ⊢[PRAAx] distanceBounded (point (value (partner F C P m) m z)) (value P m z) one R) := by
  intro z near
  have d := le_trans hR (le_add_right R R)
  have b := (root_bounds _ _ _ _ _ hi rank (Common.one_le_mul _ _ (Common.one_le_succ _) d) hu).andE₁
  have e := point_distance _ _ _ _ d (defect _ _ _ _ _ _ _ hi rank d hu)
  exact distance_radius_mono _ _ _ _ _ _ d hR (le_congr (by ipra_ring : Γ ⊢[PRAAx] one*(R+R) ≐ (one+one)*R) (.eqRefl _) (le_refl _))
    (distance_triangle_same _ _ _ _ _ _ d e (compare F P m R _ z hR b near))

#print axioms point_value
#print axioms compare
#print axioms two_sides
#print axioms paired

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
