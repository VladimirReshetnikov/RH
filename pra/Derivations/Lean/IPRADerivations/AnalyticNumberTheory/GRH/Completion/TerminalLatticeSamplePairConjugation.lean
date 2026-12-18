import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalPolynomialConjugation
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
open GaussianRationalConjugation (point point_distance)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (horner_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open TerminalGeneratorReadback (value)
open TerminalLatticeSource (radius accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_value (P m z : PTm n) : Γ ⊢[PRAAx]
    point (value P m z) ≐ value P m (point z) :=
  RationalPolynomialConjugation.point_value P m z

def demand (F P m R : PTm n) :=
  accuracy (coeffs P m) (one+radius F m) (R+R)

ipra_subst demand [subst_coeffs,TerminalLatticeSource.subst_accuracy]

theorem compare (F P m R x z : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z (radius F m) one)
    (near : Γ ⊢[PRAAx] distanceBounded (point x) z one (demand F P m R)) :
    Γ ⊢[PRAAx] distanceBounded (point (value P m x)) (value P m z) one (R+R) :=
  RationalPolynomialConjugation.compare_conjugate P m _ _ _ _ hR hz near

theorem two_sides (P Q m z R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (e : Γ ⊢[PRAAx] distanceBounded (point (value Q m z)) (value P m z) one R) :
    Γ ⊢[PRAAx] distanceBounded (point (value P m z)) (value Q m z) one R :=
  RationalPolynomialConjugation.reverse_conjugate hR (horner_canonical _ _ _) e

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
