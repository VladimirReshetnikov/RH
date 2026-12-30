import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianEnergyBox
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedTotal

/-! # Linear forms on a box of named coordinates

The coefficient data may vary independently of the vector. A single
box test at precision zero bounds every clock used in the products
and hence every observation of an equivalent linear form. Each term
is charged only its own coefficient radius. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedLinearForm

open_ipra

open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_same)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at multiply_fast subst_multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at)
open GaussianNamedEnergy (inside inside_at change_clock)
open GaussianNamedFiniteProductFamily (regularRows regular_at radius radiusBody)
open GaussianNamedFiniteSumFamily (body term_at)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def address (f g : PR 2) (t u : PTm 2) : PTm 2 :=
  multiplyData g f (inst2 u (var 0) (sndT (var 1))) (inst2 t (var 0) (fstT (var 1)))

def nameF (f g : PR 2) (t u : PTm 2) :=
  GaussianNamedFiniteSumFamily.nameF (multiplyF g f) (address f g t u)

def data (N x y : PTm n) := GaussianNamedFiniteSumFamily.data N (pairT x y)

ipra_subst data [GaussianNamedFiniteSumFamily.subst_data]

theorem address_at (f g : PR 2) (t u : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (address f g t u) i (pairT x y) ≐
      multiplyData g f (inst2 u i y) (inst2 t i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (address f g t u) ≐ _
  simp only [address,subst_multiplyData,subst_inst2,subst_sndT,subst_fstT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (multiplyData g f (var 0) (var 1) : PTm 2)
    with [congrInst2 u (.eqRefl i) (snd_pair x y),congrInst2 t (.eqRefl i) (fst_pair x y)]
    using [subst_multiplyData]

theorem regular (f g : PR 2) (t u : PTm 2) (N x y : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] regularRows g u N y) :
    Γ ⊢[PRAAx] pointCN (nameF f g t u) (data N x y) := by
  refine GaussianNamedFiniteSumFamily.regular (multiplyF g f) (address f g t u) N (pairT x y) ?_
  ipra_enter [hi] with [hf,hg] using [subst_pairT]
  ipra_rw [address_at] using [GaussianEuclideanDistanceName.subst_pointCN]
  exact multiply_fast _ _ _ _ (regular_at _ _ _ _ _ hg hi) (regular_at _ _ _ _ _ hf hi)

theorem term_bound (f g : PR 2) (t u : PTm 2) (N x y r B p i : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (two*(two*B)) r)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] regularRows g u N y)
    (box : Γ ⊢[PRAAx] inside f t N x zero r (two*B)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (inst2 (body (multiplyF g f) (address f g t u)) i
      (pairT p (pairT x y))) (inst2 (radiusBody g u) i y*r) B := by
  let a := inst2 u i y
  let z := inst2 t i x
  let k := GaussianFastValueCut.exponent (multiplyModulus g f a z) p
  have weight : Γ ⊢[PRAAx] bounded (ap2 g k a) (inst2 (radiusBody g u) i y) one := by
    simpa only [a,inst2,radiusBody,GaussianNameBounds.subst_U] using
      GaussianNameBounds.sample_bound g a k (regular_at g u N y i hg hi)
  have value := change_clock f z k zero r B hb hr (regular_at f t N x i hf hi)
    (inside_at f t N x zero r (two*B) i box hi)
  have read := (term_at (Γ := Γ) (multiplyF g f) (address f g t u) i p (pairT x y)).eqTrans
    ((congrAp2 (multiplyF g f) (.eqRefl p) (address_at f g t u i x y)).eqTrans
      (multiply_at g f a z p))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    ((GaussianFastValueCut.recode_bound_iff _ _ _ hb).iffMpr (bounded_product_one_left hb weight value))

theorem sample_bound (f g : PR 2) (t u : PTm 2) (N x y H r B p : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (two*(two*B)) r)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] regularRows g u N y)
    (cap : Γ ⊢[PRAAx] le (radius g u N y) H)
    (box : Γ ⊢[PRAAx] inside f t N x zero r (two*B)) :
    Γ ⊢[PRAAx] bounded (ap2 (nameF f g t u) p (data N x y)) (H*r) B := by
  refine bound_congr (GaussianNamedFiniteSumFamily.sample_at (multiplyF g f) (address f g t u)
    p N (pairT x y)).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine bounded_radius_mono_same hb (mul_le_mul_right r cap) ?_
  refine GaussianRationalRelativeNormAlgebra.weighted_total (g := radiusBody g u)
    (y := y) (B := r) hb ?_
  ipra_enter [hi] with [hb,hr,hf,hg,box] using [subst_pairT,subst_inst2,
    GaussianNamedEnergy.subst_inside,GaussianRationalMetric.subst_bounded]
  exact term_bound _ _ _ _ _ _ _ _ _ _ _ hb hr hf hg box hi

/-- The two units of possible error in a nearby observation fit in r/B. -/
theorem nearby (f g : PR 2) (t u : PTm 2) (N x y z H r B p : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (two*(two*B)) r)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] regularRows g u N y)
    (cap : Γ ⊢[PRAAx] le (radius g u N y) H)
    (box : Γ ⊢[PRAAx] inside f t N x zero r (two*B))
    (dist : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded z (ap2 (nameF f g t u) p (data N x y)) two one) :
    Γ ⊢[PRAAx] bounded z ((H+one)*r) B := by
  have est := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ (le_refl one) hb dist
    (sample_bound f g t u N x y H r B p hb hr hf hg cap box)
  have room : Γ ⊢[PRAAx] le (two*B) r :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (two*B) Common.one_le_two)) hr
  exact bounded_radius_mono_same hb
    (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ room (le_refl ((H*r)*one))))
    (bound_congr (.eqRefl _) (.eqRefl _) (one_mul B) est)

theorem bound (f g h : PR 2) (t u : PTm 2) (N x y z H r B p : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (two*(two*B)) r)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] regularRows g u N y)
    (cap : Γ ⊢[PRAAx] le (radius g u N y) H)
    (box : Γ ⊢[PRAAx] inside f t N x zero r (two*B))
    (eq : Γ ⊢[PRAAx] crossEquivalent h (nameF f g t u) z (data N x y)) :
    Γ ⊢[PRAAx] bounded (ap2 h p z) ((H+one)*r) B := by
  have dist := GaussianRationalDistanceOrder.distance_radius_mono_den (le_refl one) (unit_positive p)
    (cross_diagonal_at p eq)
  exact nearby f g t u N x y (ap2 h p z) H r B p hb hr hf hg cap box dist

#print axioms address_at
#print axioms regular
#print axioms term_bound
#print axioms sample_bound
#print axioms nearby
#print axioms bound

end LeanProofs.IPRA.Analysis.GaussianNamedLinearForm
