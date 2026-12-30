import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianEnergyCoordinate
import IPRADerivations.Analysis.Names.Approximation.GaussianNameBounds
import IPRADerivations.Core.LogicTactics

/-! # Energy outside a box at one common precision

If all coordinates at the energy sampler's individual clocks had
modulus at most A/(2B), then at any common clock their moduli would
be at most A/B, provided A ≥ 4B. Conversely, failure of containment
at one clock forces the lower bound at every energy observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedEnergy

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteSumFamily (data)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance)
open GaussianRationalNaturalScale (naturalPoint)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inside (f : PR 2) (t : PTm 2) (N x k A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    bounded (ap2 f (Syn.shift k) (inst2 t (var 0) (Syn.shift x))) (Syn.shift A) (Syn.shift B))

ipra_subst inside [Syn.subst_shift,Syn.shift_subst]

theorem inside_at (f : PR 2) (t : PTm 2) (N x k A B i : PTm n)
    (h : Γ ⊢[PRAAx] inside f t N x k A B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (ap2 f k (inst2 t i x)) A B := by
  ipra_elim h at i with [hi] using [inside,GaussianRationalMetric.subst_bounded]

theorem sample_distance (f : PR 2) (x k p : PTm n) (h : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] distanceBounded (ap2 f k x) (ap2 f p x) two one := by
  refine distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ (unit_positive k) (unit_positive p)) (le_refl one) ?_
    (GaussianNameEquivalence.point_at _ _ _ _ h)
  exact le_congr (by ipra_ring) (by ipra_ring)
    (add_le_add₂ (mul_le_mul_left (unit k) (unit_positive p))
      (mul_le_mul_right (unit p) (unit_positive k)))

theorem change_clock (f : PR 2) (x k p A B : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le (two*(two*B)) A)
    (h : Γ ⊢[PRAAx] pointCN f x) (hp : Γ ⊢[PRAAx] bounded (ap2 f p x) A (two*B)) :
    Γ ⊢[PRAAx] bounded (ap2 f k x) A B := by
  have hD := positive_product _ _ Common.one_le_two hb
  have est := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _
    (le_refl one) hD (sample_distance f x k p h) hp
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) hD) hb ?_ est
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_right B (add_le_add₂ ha (le_refl A)))

theorem inside_of_small_energy (f : PR 2) (t : PTm 2) (N x k p A B J : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le (two*(two*B)) A)
    (hc : Γ ⊢[PRAAx] le ((two*B)*(two*B)*J) (A*A))
    (h : Γ ⊢[PRAAx] regularRows f t N x)
    (miss : Γ ⊢[PRAAx] neg (rationalLE (fstT (naturalPoint J)) (fstT (ap2 (nameF f t) p (data N x))))) :
    Γ ⊢[PRAAx] inside f t N x k A B := by
  ipra_enter [hi] with [hb,ha,hc,h,miss] using [GaussianNamedFiniteSumFamily.subst_data,
    GaussianRationalNaturalScale.subst_naturalPoint,RationalArgmin.subst_rationalLE]
  ipra_scope i sh Δ
  have hd := positive_product _ _ Common.one_le_two hb
  let z := coordinate f t i (sh p) (sh N) (sh x)
  have small : Δ ⊢[PRAAx] bounded z (sh A) (two*sh B) := by
    refine .orE (RationalArgmin.total (qnormSq z) (squaredTolerance (sh A) (two*sh B))) Prf.hyp0 ?_
    exact .botE _ (miss.wk.impE (sample_lower f t _ _ _ _ _ _ _ hi.wk hd.wk hc.wk Prf.hyp0))
  exact change_clock _ _ _ _ _ _ hb ha (regular_at _ _ _ _ _ h hi) small

theorem outside_lower (f : PR 2) (t : PTm 2) (N x k p A B J : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le (two*(two*B)) A)
    (hc : Γ ⊢[PRAAx] le ((two*B)*(two*B)*J) (A*A))
    (h : Γ ⊢[PRAAx] regularRows f t N x) (out : Γ ⊢[PRAAx] neg (inside f t N x k A B)) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J)) (fstT (ap2 (nameF f t) p (data N x))) := by
  ipra_by_contra miss with *
  exact out.impE (inside_of_small_energy _ _ _ _ _ _ _ _ _ hb ha hc h miss)

#print axioms inside_at
#print axioms sample_distance
#print axioms change_clock
#print axioms inside_of_small_energy
#print axioms outside_lower

end LeanProofs.IPRA.Analysis.GaussianNamedEnergy
