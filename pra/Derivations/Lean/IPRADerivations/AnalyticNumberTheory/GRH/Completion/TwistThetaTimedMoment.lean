import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairNorm

/-! The original sqrt-time prefactor contributes one factor of the time
to the squared theta moment and to every collapsed pair. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTimedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalFiniteSum (sum multiplyBody sum_multiply)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open TwistThetaFamilyReindex (moment familyData)
open TwistThetaCharacterFold (weightBody pairWeight fold_by_pair)
open TwistThetaPairNorm (pair_weight_bound)
open TwistSquarePairIndex (leftIndex rightIndex pairSize)
open TwistOddPartSquare (oddPart)
open TwistReflectedJacobiBound (magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def timedMoment (f : PTm 2) (N X U V x : PTm n) : PTm n :=
  qmul (radiusPoint U V) (moment f N X x)

/-- The finite time-scaled moment is the same collapsed pair fold,
with the original time multiplying each pair weight. -/
theorem timed_fold (f : PTm 2) (N X U V x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] timedMoment f N X U V x ≐
      sum (multiplyBody (weightBody f)) (pairSize N) (pairT (radiusPoint U V) (familyData N X x)) :=
  (qmul_congr (.eqRefl _) (fold_by_pair f N X x hN)).eqTrans
    (sum_multiply (weightBody f) (radiusPoint U V) (pairSize N) (familyData N X x)).eqSymm

theorem timed_pair_bound (f : PTm 2) (N X j x U V A B C D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (first : Γ ⊢[PRAAx] bounded (inst2 f (quo j N) x) A B)
    (second : Γ ⊢[PRAAx] bounded (inst2 f (rem j N) x) C D) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint U V) (pairWeight f N X j x))
      (U*magnitude X (oddPart (leftIndex N j*rightIndex N j))*A*C) (V*B*D) := by
  have pair := pair_weight_bound f N X j x A B C D hB hD first second
  exact bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (bounded_product _ _ U V _ (B*D) hV (Common.one_le_mul B D hB hD) (radius_bounded U V hV) pair)

#print axioms timed_fold
#print axioms timed_pair_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTimedMoment
