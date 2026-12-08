import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneHarmonicPrefix
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference

/-!
# The distance of two finite sums whose rows differ by harmonic radii

Let `f`, `g` be two bodies of finite Gaussian rational sums with data `x`, `y`.

* `harmonicRows f g N C D x y` states that for every `i < N` the rows `f i x` and `g i y` are
  within `C / (D·(i+1))` of each other.
* `prefix_distance`: if the rows are harmonic and `N ≤ 2^L`, the two sums of length `N` are within
  `C·(1+L) / D` of each other.

The reciprocal-square analogue is `GaussianReciprocalSquarePrefixDistance.prefix_distance`, whose
radius does not grow with the length. Here the radius grows like the logarithm `L` of the length;
this is the form needed for row errors of size `1/N`, as they occur for Dirichlet rows at real part
close to one.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHarmonicPrefixDistance

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S S_at_succ hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSum (fact_quo)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (bound_congr)
open Products (fact)
open RationalHarmonicDyadicUpper (upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For every `i < N` the rows `f i x` and `g i y` are within `C / (D·(i+1))` of each other. -/
def harmonicRows (f g : PTm 2) (N C D x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ distanceBounded
    (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
    (Syn.shift C) (Syn.shift D*succ (var 0)))

ipra_subst harmonicRows [Syn.shift_subst,Syn.subst_shift]

/-- A harmonic row hypothesis at one live index. -/
theorem row_at (f g : PTm 2) (N C D x y i : PTm n)
    (h : Γ ⊢[PRAAx] harmonicRows f g N C D x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) C (D*succ i) := by
  have e := h.allE i
  simp only [Fm.subst_imp,subst_lt,GaussianRationalMetric.subst_distanceBounded,
    subst_inst2,PTm.subst_mul,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at e
  exact e.impE hi

private def prefixBound (f g : PTm 2) (i x y C D F : PTm n) : Fm PTm n :=
  bounded (sum (differenceBody f g) i (pairT x y)) (C*S i F) (D*F)

ipra_subst prefixBound [subst_bounded, subst_sum, S, subst_ap2, PTm.subst_mul, subst_pairT]

private theorem scaled_step (A i F : PTm n) :
    Γ ⊢[PRAAx] A*S (succ i) F ≐ A*S i F+A*quo F (succ i) := by
  ipra_lc 𝔞 A*natEq (S_at_succ i F)

private theorem fact_prefix (f g : PTm 2) (N C D x y : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] harmonicRows f g N C D x y) :
    Γ ⊢[PRAAx] prefixBound f g N x y C D (fact N) := by
  let F := fact N
  let I : Fm PTm (n+1) := prefixBound f g (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift C)
    (Syn.shift D) (Syn.shift F)
  have hF := Common.one_le_of_pos (fact_pos (Γ := Γ) N)
  ipra_qfind_upto N with I (le_QF _ _) [I, F, subst_prefixBound]
  · have e : Γ ⊢[PRAAx] C*S zero F ≐ zero :=
      (congrMul (.eqRefl C) (LeanProofs.IPRA.sum_zero hB F)).eqTrans (mul_zero C)
    exact bound_congr (GaussianRationalFiniteSum.sum_zero (differenceBody f g) (pairT x y)).eqSymm
      e.eqSymm (.eqRefl _) (zero_bounded zero (D*F) (positive_product D F hD hF))
  · ipra_step [ih, hi] with [h, hF, hD] using [I, F, fact, subst_ap2, subst_harmonicRows,
      subst_prefixBound]
    let m : PTm (n+1) := var 0
    let c := Syn.shift C
    let d := Syn.shift D
    let t := Syn.shift x
    let u := Syn.shift y
    let G := fact (Syn.shift N)
    have row := bound_congr (difference_body_at f g m t u).eqSymm (.eqRefl _) (.eqRefl _)
      (row_at f g (Syn.shift N) c d t u m h hi)
    have clear : _ ⊢[PRAAx] G ≐ succ m*quo G (succ m) := fact_quo hi
    have equal : _ ⊢[PRAAx] (c*quo G (succ m))*(d*succ m) ≐ c*(d*G) :=
      (by ipra_ring : _ ⊢[PRAAx] (c*quo G (succ m))*(d*succ m) ≐
        c*(d*(succ m*quo G (succ m)))).eqTrans
        (congrMul (.eqRefl c) (congrMul (.eqRefl d) clear.eqSymm))
    have hdG := positive_product d G hD hF
    have scaled : _ ⊢[PRAAx] bounded (inst2 (differenceBody f g) m (pairT t u))
        (c*quo G (succ m)) (d*G) :=
      bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD (Common.one_le_succ m)) hdG
        (le_congr (.eqRefl _) equal.eqSymm (le_refl (c*(d*G)))) row
    have combined := bounded_sum_same _ _ _ _ (d*G) hdG ih scaled
    exact bound_congr (GaussianRationalFiniteSum.sum_succ (differenceBody f g) m (pairT t u)).eqSymm
      (scaled_step c m G).eqSymm (.eqRefl _) combined

/-- **The distance of two sums with harmonic row errors.** If the rows of two finite sums of
length `N ≤ 2^L` are within `C / (D·(i+1))` of each other, the sums are within `C·(1+L) / D`. -/
theorem prefix_distance (f g : PTm 2) (N C D L x y : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] harmonicRows f g N C D x y) (hN : Γ ⊢[PRAAx] le N (unit L)) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (C*(one+L)) D := by
  let F := fact N
  have hF := Common.one_le_of_pos (fact_pos (Γ := Γ) N)
  have raw : Γ ⊢[PRAAx] bounded (sum (differenceBody f g) N (pairT x y)) (C*S N F) (D*F) :=
    fact_prefix f g N C D x y hD h
  have pay : Γ ⊢[PRAAx] le ((C*S N F)*D) ((C*(one+L))*(D*F)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (C*D) (upper N L F hN))
  exact bound_congr (finite_sum_difference f g N x y) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (positive_product D F hD hF) hD pay raw)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHarmonicPrefixDistance
