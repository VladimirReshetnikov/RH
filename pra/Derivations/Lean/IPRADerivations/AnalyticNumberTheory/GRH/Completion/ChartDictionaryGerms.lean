import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermOverlap
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Sums and products of germs in the format of the continuation

The continuation consumes a germ as a coefficient table `C` of length `d+1` with canonical
coefficients (`PrimeRemainderLaplaceCauchyDiskCaps.canonicalCoefficients C d J`), a cap
`diskCap C R S B D`, and, between consecutive centres, the change of centre
`FinitePolePilotTransfer.chartOverlap New Old e`:

  `|New(v/8) - Old((4+v)/8)| ≤ 2^-e`   for `|v| ≤ 1`.

This module closes these three formats under sums and products of tables.

* Sums. `sumTable G H d` is the coefficientwise sum of two tables of length `d+1`
  (`GaussianCoefficientL1.addCoefficients`); `sum_evaluation`: its value is `G(z) + H(z)`;
  `sum_canonical`, `sum_disk_cap` (`|G| ≤ A/D`, `|H| ≤ A'/D` give `|G+H| ≤ (A+A')/D`), and
  `sum_overlap`: overlaps with error `2^-(e+1)` of the summands give the overlap with error `2^-e`
  of the sums.
* Products. `productTable G H N M` is the exact product table of degree `N+M`
  (`GaussianRationalPolynomialProduct.product`); `product_table_evaluation`, `product_table_canonical`,
  `product_disk_cap` (`|G| ≤ A/D`, `|H| ≤ A'/D'` give `|GH| ≤ AA'/(DD')`), and `product_overlap`:
  if `|G'| ≤ B` and `|H| ≤ B` on the unit disk, `2B ≤ 2^b`, and the factors overlap with error
  `2^-(e+b)`, then the products overlap with error `2^-e`. The error identity is
  `G'H' - GH = G'(H' - H) + (G' - G)H`, read at the points `v/8` (new chart) and `(4+v)/8` (old
  chart), both in the unit disk.

The product table has degree `N+M`: no truncation is done here. A consumer that needs a degree
`d < N+M` must truncate and pay the tail (as `WideCapTruncation` does for the windows).

Not proved here: no mathematical input is assumed; the caps and overlaps of the factors are the
hypotheses of the transport theorems, together with the displayed order relations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryGerms

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open GaussianCoefficientL1 (addCoefficients add_lookup zip_length addF subst_addCoefficients)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianOffDominantTerms (term)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (canonical evaluate qadd qmul qadd_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalQuadratureDifference (leftBody rightBody)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap overlap_at subst_chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open LogDerivGermOverlap (new_point_bound old_point_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Canonical coefficients -/

/-- All entries canonical, in the format of the continuation. -/
theorem canonical_of_all (C d J : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients C) :
    Γ ⊢[PRAAx] canonicalCoefficients C d J := by
  unfold canonicalCoefficients
  ipra_enter [_hj] with [hC,h] using [subst_length,GaussianRationalSyntheticDivision.subst_canonicalCoefficients]
  have hi := lt_congr (.eqRefl _) hC.eqSymm
    (Common.lt_succ_of_le (Common.monus_le_self (Syn.subst (fun i => var i.succ) d) (var 0)))
  ipra_elim h at (monus (Syn.subst (fun i => var i.succ) d) (var 0)) with [hi]
    using [GaussianRationalSyntheticDivision.canonicalCoefficients, coefficient]

/-! ### Sums -/

/-- The coefficientwise sum of two tables of length `d+1`. -/
def sumTable (G H d : PTm n) : PTm n := addCoefficients G H (succ d)
ipra_subst sumTable [subst_addCoefficients]

theorem sum_length (G H d : PTm n) : Γ ⊢[PRAAx] length (sumTable G H d) ≐ succ d :=
  zip_length addF G H (succ d)

theorem sum_coefficient (G H d j : PTm n) :
    Γ ⊢[PRAAx] coefficient (sumTable G H d) d j ≐ qadd (coefficient G d j) (coefficient H d j) :=
  add_lookup G H (succ d) (monus d j) (Common.lt_succ_of_le (Common.monus_le_self d j))

theorem sum_canonical (G H d J : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (sumTable G H d) d J := by
  unfold canonicalCoefficients
  ipra_enter [_hj] using [subst_sumTable]
  exact GaussianRationalHorner.canonical_congr (sum_coefficient _ _ _ (var 0)) (qadd_canonical _ _)

private theorem left_at (f : PTm 2) (i d : PTm n) :
    inst2 (leftBody f) i d = inst2 f i (fstT d) := by
  simp only [leftBody, inst2, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp

private theorem right_at (g : PTm 2) (i d : PTm n) :
    inst2 (rightBody g) i d = inst2 g i (sndT d) := by
  simp only [rightBody, inst2, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp

private theorem left_sum (f : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (leftBody f) N (pairT x y) ≐ GaussianRationalFiniteSum.sum f N x := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_pairT, left_at]; exact congrInst2 f (.eqRefl _) (fst_pair _ _)

private theorem right_sum (g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (rightBody g) N (pairT x y) ≐ GaussianRationalFiniteSum.sum g N y := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_pairT, right_at]; exact congrInst2 g (.eqRefl _) (snd_pair _ _)

/-- The value of the sum table is the sum of the values. -/
theorem sum_evaluation (G H d z : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (sumTable G H d) z ≐ qadd (evaluate G z) (evaluate H z) := by
  let P := GaussianRationalPowerExpansion.data G d z; let Q := GaussianRationalPowerExpansion.data H d z
  refine (evaluate_power_sum (sumTable G H d) d z (sum_length G H d)).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ (pairT P Q) ?_).eqTrans
      (((GaussianRationalFiniteSum.sum_add _ _ (succ d) (pairT P Q)).eqTrans
        (qadd_congr (left_sum termBody (succ d) P Q) (right_sum termBody (succ d) P Q))).eqTrans
          (qadd_congr (evaluate_power_sum G d z hG) (evaluate_power_sum H d z hH)).eqSymm))
  ipra_enter [_hi] using [P, Q, subst_sumTable, subst_pairT, GaussianRationalPowerExpansion.subst_data]
  rw [left_at, right_at]
  let A := Syn.shift G; let B := Syn.shift H; let D := Syn.shift d; let Z := Syn.shift z
  have e : (lt (var 0) (succ D) :: Γ.map Fm.shift) ⊢[PRAAx]
      term (sumTable A B D) D Z (var 0) ≐ qadd (term A D Z (var 0)) (term B D Z (var 0)) := by
    unfold term; exact (qmul_congr (sum_coefficient _ _ _ _) (.eqRefl _)).eqTrans (by ipra_gauss_eq)
  exact (term_body_at (sumTable A B D) D Z (var 0)).eqTrans (e.eqTrans
    (qadd_congr ((congrInst2 termBody (.eqRefl _) (fst_pair _ _)).eqTrans (term_body_at A D Z (var 0)))
      ((congrInst2 termBody (.eqRefl _) (snd_pair _ _)).eqTrans (term_body_at B D Z (var 0)))).eqSymm)

/-- `|G| ≤ A/D` and `|H| ≤ A'/D` on a disk give `|G + H| ≤ (A+A')/D` there. -/
theorem sum_disk_cap (G H d R S A A' D : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hD : Γ ⊢[PRAAx] le one D)
    (capG : Γ ⊢[PRAAx] diskCap G R S A D) (capH : Γ ⊢[PRAAx] diskCap H R S A' D) :
    Γ ⊢[PRAAx] diskCap (sumTable G H d) R S (A+A') D := by
  unfold diskCap
  ipra_enter [hw] with [hG,hH,hD,capG,capH] using [subst_length,subst_sumTable,subst_diskCap]
  exact bound_congr (sum_evaluation _ _ _ (var 0) hG hH).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hD (disk_cap_at _ _ _ _ _ _ capG hw) (disk_cap_at _ _ _ _ _ _ capH hw))

/-- Halving the error: `(1+1)/2^(e+1) ≤ 1/2^e`. -/
theorem double_error (e : PTm n) : Γ ⊢[PRAAx] le ((one+one)*unit e) (one*unit (succ e)) := by
  unfold unit; ipra_le! with [pw_succ two e]

/-- The distance of two sums is at most the sum of the distances. -/
theorem sum_distance (a' b' a b e : PTm n)
    (ha : Γ ⊢[PRAAx] distanceBounded a' a one (unit (succ e)))
    (hb : Γ ⊢[PRAAx] distanceBounded b' b one (unit (succ e))) :
    Γ ⊢[PRAAx] distanceBounded (qadd a' b') (qadd a b) one (unit e) :=
  bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _) (double_error e)
    (bound_congr (by ipra_gauss_eq : Γ ⊢[PRAAx] qadd (qsub a' a) (qsub b' b) ≐ qsub (qadd a' b') (qadd a b))
      (.eqRefl _) (.eqRefl _) (bounded_sum_same _ _ one one _ (unit_positive (succ e)) ha hb))

/-- **Overlap of sums.** Overlaps with error `2^-(e+1)` of the summands give the overlap with
error `2^-e` of the sums. -/
theorem sum_overlap (G' H' d' G H d e : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ d') (hH' : Γ ⊢[PRAAx] length H' ≐ succ d')
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (ovG : Γ ⊢[PRAAx] chartOverlap G' G (succ e)) (ovH : Γ ⊢[PRAAx] chartOverlap H' H (succ e)) :
    Γ ⊢[PRAAx] chartOverlap (sumTable G' H' d') (sumTable G H d) e := by
  unfold chartOverlap
  ipra_enter [hv] with [hG',hH',hG,hH,ovG,ovH] using [subst_length,subst_sumTable,subst_chartOverlap]
  exact distance_congr (sum_evaluation _ _ _ _ hG' hH').eqSymm (sum_evaluation _ _ _ _ hG hH).eqSymm
    (.eqRefl _) (.eqRefl _) (sum_distance _ _ _ _ _ (overlap_at _ _ _ (var 0) ovG hv) (overlap_at _ _ _ (var 0) ovH hv))

/-! ### Products -/

/-- The exact product table of two tables of degrees `N` and `M`. -/
def productTable (G H N M : PTm n) : PTm n := product G H N M
ipra_subst productTable [subst_product]

theorem product_table_length (G H N M : PTm n) : Γ ⊢[PRAAx] length (productTable G H N M) ≐ succ (N+M) :=
  product_length G H N M

theorem product_table_evaluation (G H N M z : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) :
    Γ ⊢[PRAAx] evaluate (productTable G H N M) z ≐ qmul (evaluate G z) (evaluate H z) :=
  product_evaluation G H N M z hG hH

theorem product_table_canonical (G H N M J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (productTable G H N M) (N+M) J :=
  canonical_of_all _ _ J (product_length G H N M) (GaussianRationalPolynomialProduct.product_canonical G H N M)

/-- `|G| ≤ A/D` and `|H| ≤ A'/D'` on a disk give `|GH| ≤ AA'/(DD')` there. -/
theorem product_disk_cap (G H N M R S A A' D D' : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (capG : Γ ⊢[PRAAx] diskCap G R S A D) (capH : Γ ⊢[PRAAx] diskCap H R S A' D') :
    Γ ⊢[PRAAx] diskCap (productTable G H N M) R S (A*A') (D*D') := by
  unfold diskCap
  ipra_enter [hw] with [hG,hH,hD,hD',capG,capH] using [subst_length,subst_productTable,subst_diskCap]
  exact bound_congr (product_table_evaluation _ _ _ _ (var 0) hG hH).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hD hD' (disk_cap_at _ _ _ _ _ _ capG hw) (disk_cap_at _ _ _ _ _ _ capH hw))

/-- The distance of two products: with `|a'| ≤ B`, `|b| ≤ B`, `2B ≤ 2^k` and distances
`2^-(e+k)` of the factors, the products are within `2^-e`. -/
theorem product_distance (a' b' a b B k e : PTm n)
    (ha' : Γ ⊢[PRAAx] bounded a' B one) (hb : Γ ⊢[PRAAx] bounded b B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    (da : Γ ⊢[PRAAx] distanceBounded a' a one (unit (e+k)))
    (db : Γ ⊢[PRAAx] distanceBounded b' b one (unit (e+k))) :
    Γ ⊢[PRAAx] distanceBounded (qmul a' b') (qmul a b) one (unit e) := by
  have hu := unit_positive (Γ := Γ) (e+k)
  refine bounded_radius_mono _ _ _ _ _ hu (unit_positive _) ?_
    (bound_congr (by ipra_gauss_eq : Γ ⊢[PRAAx] qadd (qmul a' (qsub b' b)) (qmul (qsub a' a) b) ≐ qsub (qmul a' b') (qmul a b))
      (.eqRefl _) (.eqRefl _) (bounded_sum_same _ _ B B _ hu
        (bound_congr (.eqRefl _) (Common.mul_one_right B) (one_mul _) (bounded_product _ _ B one one _ (le_refl one) hu ha' db))
        (bound_congr (.eqRefl _) (one_mul B) (Common.mul_one_right _) (bounded_product _ _ one _ B one hu (le_refl one) da hb))))
  dsimp only [unit] at hB ⊢; ipra_le! with [pw_add two e k, mul_le_mul_right (pw two e) hB]

private theorem unit_disk (X B p : PTm n) (cap : Γ ⊢[PRAAx] diskCap X one one B one)
    (hp : Γ ⊢[PRAAx] bounded p (num 10) (num 16)) : Γ ⊢[PRAAx] bounded (evaluate X p) B one :=
  disk_cap_at _ _ _ _ _ _ cap
    (bounded_radius_mono p (num 10) (num 16) one one (by ipra_le!) (le_refl one) (by ipra_le!) hp)

/-- **Overlap of products.** If the new first factor `G'` and the old second factor `H` are at most
`B` on the unit disk, `2B ≤ 2^k`, and the factors overlap with error `2^-(e+k)`, then the products
overlap with error `2^-e`. -/
theorem product_overlap (G' H' N' M' G H N M B k e : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ N') (hH' : Γ ⊢[PRAAx] length H' ≐ succ M')
    (hG : Γ ⊢[PRAAx] length G ≐ succ N) (hH : Γ ⊢[PRAAx] length H ≐ succ M)
    (capG' : Γ ⊢[PRAAx] diskCap G' one one B one) (capH : Γ ⊢[PRAAx] diskCap H one one B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    (ovG : Γ ⊢[PRAAx] chartOverlap G' G (e+k)) (ovH : Γ ⊢[PRAAx] chartOverlap H' H (e+k)) :
    Γ ⊢[PRAAx] chartOverlap (productTable G' H' N' M') (productTable G H N M) e := by
  unfold chartOverlap
  ipra_enter [hv] with [hG',hH',hG,hH,capG',capH,hB,ovG,ovH] using [subst_length,subst_productTable,
    subst_diskCap,subst_chartOverlap,subst_unit]
  exact distance_congr (product_table_evaluation _ _ _ _ _ hG' hH').eqSymm
    (product_table_evaluation _ _ _ _ _ hG hH).eqSymm (.eqRefl _) (.eqRefl _)
    (product_distance _ _ _ _ _ _ _ (unit_disk _ _ _ capG' (new_point_bound (var 0) hv))
      (unit_disk _ _ _ capH (old_point_bound (var 0) hv)) hB
      (overlap_at _ _ _ (var 0) ovG hv) (overlap_at _ _ _ (var 0) ovH hv))

#print axioms sum_evaluation
#print axioms sum_disk_cap
#print axioms sum_overlap
#print axioms product_table_canonical
#print axioms product_disk_cap
#print axioms product_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryGerms
