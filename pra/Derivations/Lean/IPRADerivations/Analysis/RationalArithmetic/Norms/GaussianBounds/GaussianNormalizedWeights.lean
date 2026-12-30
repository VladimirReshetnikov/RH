import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianReproducingSum
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! # Exact normalization of weights for a finite sum

Compute a common divisor from the unscaled weights and the
central factors. A nonzero divisor makes the normalized sum
exactly one. This eliminates the scalar error even for large
central values. -/

set_option autoImplicit false
set_option maxHeartbeats 1740000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone reciprocal subst_reciprocal normNumerator reciprocal_identity)
open MetricTactics (distance_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m b a f : PTm 2} {x w H R Q : PTm n}

def normalizedWeights (m b a : PTm 2) : PTm 2 :=
  qmul (reciprocal (sum (qmul b a) (inst2 m zero (var 1)) (var 1))) a

private theorem pull_left (x y z : PTm n) :
    Γ ⊢[PRAAx] qmul x (qmul y z) ≐ qmul y (qmul x z) := by ipra_gauss_eq

theorem normalize_sum (m b a : PTm 2) (x : PTm n) :
    let M := inst2 m zero x
    let s := sum (qmul b a) M x
    (Γ ⊢[PRAAx] le one (normNumerator s)) →
    (Γ ⊢[PRAAx] sum (qmul b (normalizedWeights m b a)) M x ≐ qone) := by
  intro M s hs
  refine Prf.eqTrans ?_ ((qmul_commutative _ _).eqTrans (reciprocal_identity s hs))
  dsimp only [s,M]
  ipra_qsum_congr [_hi] using [subst_reciprocal,subst_sum,subst_inst2]
  simp only [normalizedWeights,inst2,subst_qmul,subst_reciprocal,subst_sum,Syn.subst_subst,
    subst_vecCons,subst_vecEmpty,Syn.subst_var,Matrix.cons_val_one,PTm.subst_zero]
  exact pull_left _ _ _

theorem normalized_reconstruction (hq : Γ ⊢[PRAAx] le one Q) (hw : Γ ⊢[PRAAx] bounded w H one)
    (center : Γ ⊢[PRAAx] centralTerms f b (inst2 m zero x) x w)
    (hs : Γ ⊢[PRAAx] le one (normNumerator (sum (qmul b a) (inst2 m zero x) x))) :
    Γ ⊢[PRAAx] distanceBounded w (sum (qmul f (normalizedWeights m b a)) (inst2 m zero x) x) R Q := by
  have scalar : Γ ⊢[PRAAx] distanceBounded qone
      (sum (qmul b (normalizedWeights m b a)) (inst2 m zero x) x) zero Q :=
    distance_congr (.eqRefl _) (normalize_sum m b a x hs).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_refl hq)
  exact reproducing_error hq center hw scalar (le_congr (mul_zero H).eqSymm (.eqRefl _) (zero_le R))

#print axioms normalize_sum
#print axioms normalized_reconstruction

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
