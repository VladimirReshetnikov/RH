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

private theorem entry_canonical (C d i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients C) :
    Γ ⊢[PRAAx] canonical (entry C (monus d i)) := by
  have hi : Γ ⊢[PRAAx] lt (monus d i) (length C) :=
    lt_congr (.eqRefl _) hC.eqSymm (Common.lt_succ_of_le (Common.monus_le_self d i))
  ipra_elim h at (monus d i) with [hi] using [GaussianRationalSyntheticDivision.canonicalCoefficients]

/-- All entries canonical, in the format of the continuation. -/
theorem canonical_of_all (C d J : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients C) :
    Γ ⊢[PRAAx] canonicalCoefficients C d J := by
  unfold canonicalCoefficients
  ipra_enter [_hj] with [hC,h] using [subst_length,GaussianRationalSyntheticDivision.subst_canonicalCoefficients]
  exact entry_canonical _ _ (var 0) hC h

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
  simp [leftBody,inst2,Syn.subst_subst]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem right_at (g : PTm 2) (i d : PTm n) :
    inst2 (rightBody g) i d = inst2 g i (sndT d) := by
  simp [rightBody,inst2,Syn.subst_subst]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem left_sum (f : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (leftBody f) N (pairT x y) ≐ GaussianRationalFiniteSum.sum f N x := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_pairT,left_at]
  exact congrInst2 f (.eqRefl _) (fst_pair _ _)

private theorem right_sum (g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (rightBody g) N (pairT x y) ≐ GaussianRationalFiniteSum.sum g N y := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_pairT,right_at]
  exact congrInst2 g (.eqRefl _) (snd_pair _ _)

/-- The value of the sum table is the sum of the values. -/
theorem sum_evaluation (G H d z : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (sumTable G H d) z ≐ qadd (evaluate G z) (evaluate H z) := by
  let U := sumTable G H d
  let P := GaussianRationalPowerExpansion.data G d z
  let Q := GaussianRationalPowerExpansion.data H d z
  have left := evaluate_power_sum (Γ := Γ) U d z (sum_length G H d)
  have right := qadd_congr (evaluate_power_sum G d z hG) (evaluate_power_sum H d z hH)
  have split : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum (GaussianRationalFiniteSum.addBody (leftBody termBody) (rightBody termBody)) (succ d) (pairT P Q) ≐
        qadd (GaussianRationalFiniteSum.sum termBody (succ d) P) (GaussianRationalFiniteSum.sum termBody (succ d) Q) :=
    (GaussianRationalFiniteSum.sum_add (leftBody termBody) (rightBody termBody) (succ d) (pairT P Q)).eqTrans
      (qadd_congr (left_sum termBody (succ d) P Q) (right_sum termBody (succ d) P Q))
  refine left.eqTrans (?_ : Γ ⊢[PRAAx] powerSum U d z ≐ qadd (evaluate G z) (evaluate H z))
  refine (GaussianRationalFiniteSum.sum_congr_bounded termBody (GaussianRationalFiniteSum.addBody (leftBody termBody) (rightBody termBody))
    (succ d) (GaussianRationalPowerExpansion.data U d z) (pairT P Q) (.allI (.impI ?_))).eqTrans
      (split.eqTrans right.eqSymm)
  let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
  let D := Syn.shift d
  let Z := Syn.shift z
  let A := Syn.shift G
  let B := Syn.shift H
  let i : PTm (n+1) := var 0
  have a := term_body_at (Γ := Δ) (sumTable A B D) D Z i
  have b := term_body_at (Γ := Δ) A D Z i
  have c := term_body_at (Γ := Δ) B D Z i
  have rhs : Δ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.addBody (leftBody termBody) (rightBody termBody)) i
      (pairT (GaussianRationalPowerExpansion.data A D Z) (GaussianRationalPowerExpansion.data B D Z)) ≐
      qadd (term A D Z i) (term B D Z i) := by
    rw [GaussianRationalFiniteSum.inst2_addBody,left_at,right_at]
    exact qadd_congr ((congrInst2 termBody (.eqRefl _) (fst_pair _ _)).eqTrans b)
      ((congrInst2 termBody (.eqRefl _) (snd_pair _ _)).eqTrans c)
  have e : Δ ⊢[PRAAx] term (sumTable A B D) D Z i ≐ qadd (term A D Z i) (term B D Z i) := by
    unfold term
    exact (qmul_congr (sum_coefficient A B D i) (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans
      ((qmul_add _ _ _).eqTrans (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _))))
  simpa only [Δ,D,Z,A,B,i,U,P,Q,Syn.shift,PTm.subst_succ,subst_sumTable,subst_pairT,
    GaussianRationalPowerExpansion.subst_data] using a.eqTrans (e.eqTrans rhs.eqSymm)

private theorem sum_cap_point (G H d R S A A' D w : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hD : Γ ⊢[PRAAx] le one D)
    (capG : Γ ⊢[PRAAx] diskCap G R S A D) (capH : Γ ⊢[PRAAx] diskCap H R S A' D)
    (hw : Γ ⊢[PRAAx] bounded w R S) :
    Γ ⊢[PRAAx] bounded (evaluate (sumTable G H d) w) (A+A') D :=
  bound_congr (sum_evaluation G H d w hG hH).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ A A' D hD (disk_cap_at _ _ _ _ _ _ capG hw) (disk_cap_at _ _ _ _ _ _ capH hw))

/-- `|G| ≤ A/D` and `|H| ≤ A'/D` on a disk give `|G + H| ≤ (A+A')/D` there. -/
theorem sum_disk_cap (G H d R S A A' D : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hD : Γ ⊢[PRAAx] le one D)
    (capG : Γ ⊢[PRAAx] diskCap G R S A D) (capH : Γ ⊢[PRAAx] diskCap H R S A' D) :
    Γ ⊢[PRAAx] diskCap (sumTable G H d) R S (A+A') D := by
  unfold diskCap
  ipra_enter [hw] with [hG,hH,hD,capG,capH] using [subst_length,subst_sumTable,subst_diskCap]
  exact sum_cap_point _ _ _ _ _ _ _ _ (var 0) hG hH hD capG capH hw

/-- Halving the error: `(1+1)/2^(e+1) ≤ 1/2^e`. -/
theorem double_error (e : PTm n) : Γ ⊢[PRAAx] le ((one+one)*unit e) (one*unit (succ e)) :=
  le_of_eq_add (d := zero) ((one_mul _).eqTrans ((pw_succ two e).eqTrans (by dsimp only [unit]; ipra_ring)))

/-- The distance of two sums is at most the sum of the distances. -/
theorem sum_distance (a' b' a b e : PTm n)
    (ha : Γ ⊢[PRAAx] distanceBounded a' a one (unit (succ e)))
    (hb : Γ ⊢[PRAAx] distanceBounded b' b one (unit (succ e))) :
    Γ ⊢[PRAAx] distanceBounded (qadd a' b') (qadd a b) one (unit e) := by
  have split : Γ ⊢[PRAAx] qsub (qadd a' b') (qadd a b) ≐ qadd (qsub a' a) (qsub b' b) := by ipra_gauss_eq
  have s := bounded_sum_same _ _ one one _ (unit_positive (succ e)) ha hb
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _) (double_error e)
    (bound_congr split.eqSymm (.eqRefl _) (.eqRefl _) s)

private theorem sum_overlap_point (G' H' d' G H d e v : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ d') (hH' : Γ ⊢[PRAAx] length H' ≐ succ d')
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (ovG : Γ ⊢[PRAAx] chartOverlap G' G (succ e)) (ovH : Γ ⊢[PRAAx] chartOverlap H' H (succ e))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (sumTable G' H' d') (qmul (radiusPoint one (num 8)) v))
      (evaluate (sumTable G H d) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit e) :=
  distance_congr (sum_evaluation G' H' d' _ hG' hH').eqSymm (sum_evaluation G H d _ hG hH).eqSymm
    (.eqRefl _) (.eqRefl _) (sum_distance _ _ _ _ e (overlap_at _ _ _ v ovG hv) (overlap_at _ _ _ v ovH hv))

/-- **Overlap of sums.** Overlaps with error `2^-(e+1)` of the summands give the overlap with
error `2^-e` of the sums. -/
theorem sum_overlap (G' H' d' G H d e : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ d') (hH' : Γ ⊢[PRAAx] length H' ≐ succ d')
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (ovG : Γ ⊢[PRAAx] chartOverlap G' G (succ e)) (ovH : Γ ⊢[PRAAx] chartOverlap H' H (succ e)) :
    Γ ⊢[PRAAx] chartOverlap (sumTable G' H' d') (sumTable G H d) e := by
  unfold chartOverlap
  ipra_enter [hv] with [hG',hH',hG,hH,ovG,ovH] using [subst_length,subst_sumTable,subst_chartOverlap]
  exact sum_overlap_point _ _ _ _ _ _ _ (var 0) hG' hH' hG hH ovG ovH hv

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

private theorem product_cap_point (G H N M R S A A' D D' w : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (capG : Γ ⊢[PRAAx] diskCap G R S A D) (capH : Γ ⊢[PRAAx] diskCap H R S A' D')
    (hw : Γ ⊢[PRAAx] bounded w R S) :
    Γ ⊢[PRAAx] bounded (evaluate (productTable G H N M) w) (A*A') (D*D') :=
  bound_congr (product_table_evaluation G H N M w hG hH).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ A D A' D' hD hD' (disk_cap_at _ _ _ _ _ _ capG hw) (disk_cap_at _ _ _ _ _ _ capH hw))

/-- `|G| ≤ A/D` and `|H| ≤ A'/D'` on a disk give `|GH| ≤ AA'/(DD')` there. -/
theorem product_disk_cap (G H N M R S A A' D D' : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (capG : Γ ⊢[PRAAx] diskCap G R S A D) (capH : Γ ⊢[PRAAx] diskCap H R S A' D') :
    Γ ⊢[PRAAx] diskCap (productTable G H N M) R S (A*A') (D*D') := by
  unfold diskCap
  ipra_enter [hw] with [hG,hH,hD,hD',capG,capH] using [subst_length,subst_productTable,subst_diskCap]
  exact product_cap_point _ _ _ _ _ _ _ _ _ _ (var 0) hG hH hD hD' capG capH hw

/-- The distance of two products: with `|a'| ≤ B`, `|b| ≤ B`, `2B ≤ 2^k` and distances
`2^-(e+k)` of the factors, the products are within `2^-e`. -/
theorem product_distance (a' b' a b B k e : PTm n)
    (ha' : Γ ⊢[PRAAx] bounded a' B one) (hb : Γ ⊢[PRAAx] bounded b B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    (da : Γ ⊢[PRAAx] distanceBounded a' a one (unit (e+k)))
    (db : Γ ⊢[PRAAx] distanceBounded b' b one (unit (e+k))) :
    Γ ⊢[PRAAx] distanceBounded (qmul a' b') (qmul a b) one (unit e) := by
  have split : Γ ⊢[PRAAx] qsub (qmul a' b') (qmul a b) ≐ qadd (qmul a' (qsub b' b)) (qmul (qsub a' a) b) := by
    ipra_gauss_eq
  have hu := unit_positive (Γ := Γ) (e+k)
  have p1 : Γ ⊢[PRAAx] bounded (qmul a' (qsub b' b)) B (unit (e+k)) :=
    bound_congr (.eqRefl _) (Common.mul_one_right B) (one_mul _)
      (bounded_product _ _ B one one (unit (e+k)) (le_refl one) hu ha' db)
  have p2 : Γ ⊢[PRAAx] bounded (qmul (qsub a' a) b) B (unit (e+k)) :=
    bound_congr (.eqRefl _) (one_mul B) (Common.mul_one_right _)
      (bounded_product _ _ one (unit (e+k)) B one hu (le_refl one) da hb)
  have s := bounded_sum_same _ _ B B _ hu p1 p2
  have pay : Γ ⊢[PRAAx] le ((B+B)*unit e) (one*unit (e+k)) :=
    le_congr (by ipra_ring) ((one_mul _).eqTrans ((pw_add two e k).eqTrans (mul_comm _ _))).eqSymm
      (mul_le_mul_right (unit e) hB)
  exact bounded_radius_mono _ _ _ _ _ hu (unit_positive _) pay (bound_congr split.eqSymm (.eqRefl _) (.eqRefl _) s)

private theorem unit_disk (X B p : PTm n) (cap : Γ ⊢[PRAAx] diskCap X one one B one)
    (hp : Γ ⊢[PRAAx] bounded p (num 10) (num 16)) : Γ ⊢[PRAAx] bounded (evaluate X p) B one :=
  disk_cap_at _ _ _ _ _ _ cap
    (bounded_radius_mono _ _ _ _ _ (le_of_eq_add (d := num 15) (by ipra_ring)) (le_refl one)
      (le_of_eq_add (d := num 6) (by ipra_ring)) hp)

private theorem product_overlap_point (G' H' N' M' G H N M B k e v : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ N') (hH' : Γ ⊢[PRAAx] length H' ≐ succ M')
    (hG : Γ ⊢[PRAAx] length G ≐ succ N) (hH : Γ ⊢[PRAAx] length H ≐ succ M)
    (capG' : Γ ⊢[PRAAx] diskCap G' one one B one) (capH : Γ ⊢[PRAAx] diskCap H one one B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    (ovG : Γ ⊢[PRAAx] chartOverlap G' G (e+k)) (ovH : Γ ⊢[PRAAx] chartOverlap H' H (e+k))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (productTable G' H' N' M') (qmul (radiusPoint one (num 8)) v))
      (evaluate (productTable G H N M) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit e) :=
  distance_congr (product_table_evaluation G' H' N' M' _ hG' hH').eqSymm
    (product_table_evaluation G H N M _ hG hH).eqSymm (.eqRefl _) (.eqRefl _)
    (product_distance _ _ _ _ B k e (unit_disk G' B _ capG' (new_point_bound v hv))
      (unit_disk H B _ capH (old_point_bound v hv)) hB (overlap_at _ _ _ v ovG hv) (overlap_at _ _ _ v ovH hv))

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
  exact product_overlap_point _ _ _ _ _ _ _ _ _ _ _ (var 0) hG' hH' hG hH capG' capH hB ovG ovH hv

#print axioms sum_evaluation
#print axioms sum_disk_cap
#print axioms sum_overlap
#print axioms product_table_canonical
#print axioms product_disk_cap
#print axioms product_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryGerms
