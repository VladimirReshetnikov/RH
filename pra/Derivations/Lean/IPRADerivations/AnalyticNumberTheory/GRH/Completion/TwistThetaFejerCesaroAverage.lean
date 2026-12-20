import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCesaro
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianKernelAverageError

/-! Average a fixed head and a uniformly close finite suffix, preserving
the exact offset in the original bilateral prefix reader. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCesaroAverage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_add_same qsum_distance_bounded qsum_split_of_eq)
open TwistThetaFejerCesaro (bilateral subst_bilateral prefixBody bilateral_at)
open TwistThetaFejerWeightedErrors (scaled_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def headDistances (f : PTm 2) (N z A D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    distanceBounded (bilateral f (var 0) (Syn.shift z)) (bilateral f (Syn.shift N) (Syn.shift z)) (Syn.shift A) (Syn.shift D))

def suffixDistances (f : PTm 2) (N L z B D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift L) ⟶ distanceBounded
    (bilateral f (Syn.shift N+var 0) (Syn.shift z)) (bilateral f (Syn.shift N) (Syn.shift z)) (Syn.shift B) (Syn.shift D))

ipra_subst headDistances [Syn.subst_shift, Syn.shift_subst]
ipra_subst suffixDistances [Syn.subst_shift, Syn.shift_subst]

private theorem suffix_at (f : PTm 2) (N L z B D i : PTm n)
    (h : Γ ⊢[PRAAx] suffixDistances f N L z B D) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] distanceBounded (bilateral f (N+i) z) (bilateral f N z) B D := by
  have result : Γ ⊢[PRAAx] lt i L ⟶ distanceBounded (bilateral f (N+i) z) (bilateral f N z) B D := by
    simpa only [suffixDistances, Fm.subst_imp, subst_lt, GaussianRationalMetric.subst_distanceBounded,
      subst_bilateral, PTm.subst_add, Syn.subst_inst_shift, Syn.inst_zero, Syn.subst_var] using h.allE i
  exact result.impE hi

/-- Combine arbitrary early and late partial sums over one sample row.
The target need only be canonical, so the same result applies to signed
and even Fourier prefixes. -/
theorem weighted_average (F : PTm 2) (N L z v A B D : PTm n)
    (hM : Γ ⊢[PRAAx] le one (N+L)) (hD : Γ ⊢[PRAAx] le one D)
    (original : Γ ⊢[PRAAx] GaussianRationalHorner.canonical v)
    (first : Γ ⊢[PRAAx] distanceBounded (sum F N z) (sum constantBody N v) (N*A) D)
    (second : Γ ⊢[PRAAx] distanceBounded (sum (offB F) L (pairT N z))
      (sum (offB constantBody) L (pairT N v)) (L*B) D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (weight one one (N+L)) (sum F (N+L) z))
      v (N*A+L*B) ((N+L)*D) := by
  let M := N+L
  let G := constantBody
  have firstRead := qsum_split_of_eq F (Γ := Γ) (N := M) (A := N) (B := L) (x := z) (.eqRefl M)
  have lastRead := qsum_split_of_eq G (Γ := Γ) (N := M) (A := N) (B := L) (x := v) (.eqRefl M)
  have totals := distance_congr firstRead.eqSymm lastRead.eqSymm (.eqRefl _) (.eqRefl _)
    (qsum_distance_add_same hD first second)
  have hw := positive_product (Γ := Γ) one M (le_refl _) hM
  have scaled := distance_mul_left hw hD (weight_bound one one M (le_refl _) hM) totals
  have eq := (qmul_congr (.eqRefl _) (constant_sum (Γ := Γ) v M)).eqTrans (scaled_constant v M hM original)
  exact distance_congr (.eqRefl _) eq (one_mul (N*A+L*B)) (by unfold M; ipra_ring) scaled

/-- Only the fixed head contributes the error proportional to its
fraction of the arithmetic mean. -/
theorem average_close (f : PTm 2) (N L z A B D : PTm n)
    (hM : Γ ⊢[PRAAx] le one (N+L)) (hD : Γ ⊢[PRAAx] le one D)
    (original : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (bilateral f N z))
    (early : Γ ⊢[PRAAx] headDistances f N z A D)
    (late : Γ ⊢[PRAAx] suffixDistances f N L z B D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (weight one one (N+L)) (sum (prefixBody f) (N+L) z))
      (bilateral f N z) (N*A+L*B) ((N+L)*D) := by
  let F := prefixBody f
  let G := constantBody
  let v := bilateral f N z
  have first : Γ ⊢[PRAAx] distanceBounded (sum F N z) (sum G N v) (N*A) D := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hD
    simpa only [headDistances, F, G, v, bilateral_at, constant_entry, Syn.shift, subst_bilateral] using early
  have second : Γ ⊢[PRAAx] distanceBounded (sum (offB F) L (pairT N z))
      (sum (offB G) L (pairT N v)) (L*B) D := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hD
    ipra_enter [hi] with [late] using [v, Syn.shift, subst_pairT, subst_bilateral, subst_suffixDistances]
    let i : PTm (n+1) := var 0
    let a := Syn.shift N
    let x := Syn.shift z
    let y := bilateral f a x
    let Δ := lt i (Syn.shift L) :: Γ.map Fm.shift
    have actual := (inst2_offB_pair (Γ := Δ) F i a x)
    have fixed := (inst2_offB_pair (Γ := Δ) G i a y)
    have point := suffix_at f a (Syn.shift L) x (Syn.shift B) (Syn.shift D) i late hi
    have read := distance_congr (by simpa only [F, bilateral_at, Δ, i, a, x, Syn.shift] using actual.eqSymm)
      (by simpa only [G, constant_entry, Δ, i, a, x, y, Syn.shift] using fixed.eqSymm) (.eqRefl _) (.eqRefl _) point
    simpa only [Δ, i, a, x, y, Syn.shift] using read
  exact weighted_average F N L z v A B D hM hD original first second

#print axioms weighted_average
#print axioms average_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCesaroAverage
