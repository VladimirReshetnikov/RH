import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramRows

/-! # Choose the two lift scales from a square trace discriminant -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open MomentParameters (shared)
open RationalMetricGraph (boundedOrder bounded_order_metric)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f X q D : PTm n}

def traceMagnitude (E C f : PTm n) :=
  magnitude (determinant (basisTraceGram E C (two*f)) (two*f))

ipra_subst traceMagnitude [subst_magnitude,subst_determinant,subst_basisTraceGram]

def liftScale (E C f g : PTm n) := pw (isqrt (traceMagnitude E C f)) (g+one)

ipra_subst liftScale [subst_traceMagnitude]

def withScale (d : TraceDiagram 2) :=
  let L := liftScale d.E d.C (sndT (fstT shared)) d.g
  {d with left := {d.left with scale := L}, right := {d.right with scale := L}}

def scales (d : TraceDiagram n) (f : PTm n) :=
  let cap := pw (traceMagnitude d.E d.C f) (d.g+one)
  (le one d.left.scale ⋏ pw d.left.scale two ≐ cap) ⋏
    (le one d.right.scale ⋏ pw d.right.scale two ≐ cap)

theorem scale_exact (d : TraceDiagram n) (ord : Γ ⊢[PRAAx] boundedOrder d.E d.a d.C (two*f) X q D)
    (sq : Γ ⊢[PRAAx] pw (isqrt (traceMagnitude d.E d.C f)) two ≐ traceMagnitude d.E d.C f) :
    let L := liftScale d.E d.C f d.g
    Γ ⊢[PRAAx] le one L ⋏ pw L two ≐ pw (traceMagnitude d.E d.C f) (d.g+one) := by
  have metric := bounded_order_metric ord
  have pos : Γ ⊢[PRAAx] le one (traceMagnitude d.E d.C f) :=
    symmetric_positive_nonzero _ _ metric.andE₁ metric.andE₂.andE₁
  refine .andI (pw_one_le (Isqrt.le_of_sq_le (le_congr (one_mul one).eqSymm (.eqRefl _) pos)) _) ?_
  unfold liftScale
  refine Prf.eqTrans (t := pw (pw (isqrt (traceMagnitude d.E d.C f)) two) (d.g+one)) ?_ ?_
  · ipra_pow_eq
  · ipra_rw [sq]

theorem read_scales (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let p := d.withScale.read w u
    let r := ((d.withScale.build mix c K).raw c K).read w u
    (Γ ⊢[PRAAx] boundedOrder p.E p.a p.C (two*r.f) X q D) →
    (Γ ⊢[PRAAx] pw (isqrt (traceMagnitude p.E p.C r.f)) two ≐ traceMagnitude p.E p.C r.f) →
    (Γ ⊢[PRAAx] p.scales r.f) := by
  intro p r ord sq
  have bound := scale_exact p ord sq
  have hl : p.left.scale = liftScale p.E p.C r.f p.g := by
    change inst2 (liftScale d.E d.C (sndT (fstT shared)) d.g) w u = _
    simp only [inst2,subst_liftScale]
    rfl
  have hr : p.right.scale = p.left.scale := rfl
  dsimp only [scales]
  rw [hr,hl]
  exact .andI bound bound

#print axioms scale_exact
#print axioms read_scales

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
