import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCoefficientName

/-!
# The original nonprincipal Taylor coefficients as one Gaussian family

The degree stays as an open argument while the modulus, retained packet
and anchor are shared. The family delegates each observation to the
same compiled scalar name.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientFamily

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (CN regularCoefficient unit)
open GaussianEuclideanDistanceName (point_cn_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalMetric (distanceBounded)
open NonprincipalTaylorCoefficientName (nameF name_pointCN sample sample_at sample_canonical source subst_source)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The shared modulus, retained packet, and anchor index. -/
def data (q b J : PTm k) : PTm k := pairT (pairT q b) J

private def packed (j s x : PTm k) : PTm k :=
  ap2 nameF s (pairT (fstT x) (pairT (sndT x) j))

/-- Open degree, requested precision, and shared data. -/
def coefficientF : PR 3 := PTm.toPR (packed (var 0) (var 1) (var 2))

ipra_subst data
ipra_subst packed [subst_ap2]

theorem coefficient_point_at (j s q b J : PTm k) : Γ ⊢[PRAAx]
    ap3 coefficientF j s (data q b J) ≐ ap2 nameF s (NonprincipalTaylorCoefficientName.data q b J j) :=
  (by simpa only [coefficientF,ap3,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    toPR_eq (Γ := Γ) (packed (var 0) (var 1) (var 2) : PTm 3) ![j,s,data q b J] :
      Γ ⊢[PRAAx] ap3 coefficientF j s (data q b J) ≐ packed j s (data q b J)).eqTrans
    (congrAp2 nameF (.eqRefl _) (congrPairT (fst_pair _ _) (congrPairT (snd_pair _ _) (.eqRefl _))))

theorem coefficient_at (j s q b J : PTm k) : Γ ⊢[PRAAx]
    ap3 coefficientF j s (data q b J) ≐ sample s q b J j :=
  (coefficient_point_at j s q b J).eqTrans (sample_at s q b J j)

theorem coefficient_canonical (j s q b J : PTm k) : Γ ⊢[PRAAx]
    canonical (ap3 coefficientF j s (data q b J)) :=
  canonical_congr (coefficient_at j s q b J) (sample_canonical s q b J j)

theorem coefficient_regular_at (j s t q b J : PTm k) (h : Γ ⊢[PRAAx] source q b) :
    Γ ⊢[PRAAx] distanceBounded (ap3 coefficientF j s (data q b J))
      (ap3 coefficientF j t (data q b J)) (unit s+unit t) (unit s*unit t) :=
  distance_congr (coefficient_point_at j s q b J).eqSymm (coefficient_point_at j t q b J).eqSymm
    (.eqRefl _) (.eqRefl _) (point_cn_at nameF _ s t (name_pointCN q b J j h))

/-- Regularity at arbitrary open degree. -/
theorem coefficient_regular (j q b J : PTm k) (h : Γ ⊢[PRAAx] source q b) :
    Γ ⊢[PRAAx] regularCoefficient coefficientF j (data q b J) := by
  unfold regularCoefficient
  ipra_enter with [h] using [subst_source,subst_data]
  exact coefficient_regular_at _ (var 1) (var 0) _ _ _ h

/-- The same coefficient program supplies a name at any finite horizon. -/
theorem coefficient_name (N q b J : PTm k) (h : Γ ⊢[PRAAx] source q b) :
    Γ ⊢[PRAAx] CN coefficientF N (data q b J) := by
  unfold CN
  ipra_enter [hi] with [h] using [subst_source,subst_data]
  clear hi
  exact coefficient_regular (var 0) _ _ _ h

theorem name_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (source (var 0) (var 1) ⟶ CN coefficientF (var 3) (data (var 0) (var 1) (var 2))) :=
  closeUniv 4 (.impI (coefficient_name _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientFamily
