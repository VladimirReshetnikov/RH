import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermTruncation

/-!
# Truncated products of germs

`ChartDictionaryGerms.productTable G H N M` is the exact product of two tables, of degree `N+M`.
The continuation carries germs of a fixed degree `d`, so a product is truncated to degree `d`:

  `truncatedProduct G H N M d = AnchorGermTruncation.truncatedTable (productTable G H N M) (N+M) d`.

The discarded tail is paid from caps of the factors on a wider disk, as in `WideCapTruncation`:
caps on `|w| ≤ R` with `2r ≤ R` give the cap of the product there, and the Cauchy estimate on the
circle `|w| = R` makes the `k`-th product coefficient at most `A A'/(D D' R^k)`. Proved here, as
object derivations for free terms:

* `product_length`, `product_canonical`: length `d+1` and canonical coefficients in the format of
  the continuation, with no hypothesis on the factors;
* `product_tail`: with `|G| ≤ A/D`, `|H| ≤ A'/D'` on `|w| ≤ R`, `2r ≤ R`, `d ≤ N+M`:
  `|G(w)H(w) - T_d(w)| ≤ (N+M-d)·A A'/(D D'·2^{d+1})` on `|w| ≤ r`;
* `product_disk_cap`: the truncated product is at most `(AA' + (N+M-d)·AA')/(DD')` on `|w| ≤ r`;
* `product_close`: with the guard `(N+M-d)·AA'·2^s ≤ DD'·2^{d+1}` and `2 ≤ R`, the truncation is
  within `2^-s` of the exact product on the unit disk (`AnchorGermTruncation.truncationClose`);
* `product_overlap`: the change of centre (`chartOverlap`) of the truncated products with error
  `2^-e`, from the overlaps of the factors with error `2^-(e+1+k)` (with `|G'|, |H| ≤ B` on the unit
  disk and `2B ≤ 2^k`, as in `ChartDictionaryGerms.product_overlap`) and the wide caps with the guards
  at `s = e+2` for both products.

Not proved here: no mathematical input is assumed; the caps and overlaps of the factors, the
positivity of the cap denominators, `d ≤ N+M` and the guards are named arguments.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorGermProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ChartDictionaryGerms (productTable product_table_length product_table_evaluation)
open AnchorGermTruncation (truncatedTable truncated_length truncated_canonical truncation_tail
  truncated_disk_cap truncationClose truncation_close_unit truncated_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product of two tables of degrees `N`, `M`, truncated to degree `d`. -/
def truncatedProduct (G H N M d : PTm n) : PTm n := truncatedTable (productTable G H N M) (N+M) d

theorem product_length (G H N M d : PTm n) : Γ ⊢[PRAAx] length (truncatedProduct G H N M d) ≐ succ d :=
  truncated_length _ _ _

theorem product_canonical (G H N M d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (truncatedProduct G H N M d) d J :=
  truncated_canonical _ _ d J (product_table_length G H N M)
    (GaussianRationalPolynomialProduct.product_canonical G H N M)

/-- The exact product inherits the caps of the factors on the wide disk. -/
theorem wide_product_cap (G H N M R A A' D D' : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (capG : Γ ⊢[PRAAx] diskCap G R one A D) (capH : Γ ⊢[PRAAx] diskCap H R one A' D') :
    Γ ⊢[PRAAx] diskCap (productTable G H N M) R one (A*A') (D*D') :=
  ChartDictionaryGerms.product_disk_cap G H N M R one A A' D D' hG hH hD hD' capG capH

/-- **Tail of the truncated product.** -/
theorem product_tail (G H N M d w r R A A' D D' : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) (hd : Γ ⊢[PRAAx] le d (N+M))
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (capG : Γ ⊢[PRAAx] diskCap G R one A D) (capH : Γ ⊢[PRAAx] diskCap H R one A' D')
    (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] distanceBounded (qmul (evaluate G w) (evaluate H w)) (evaluate (truncatedProduct G H N M d) w)
      (monus (N+M) d*(A*A')) ((D*D')*unit (succ d)) :=
  distance_congr (product_table_evaluation G H N M w hG hH) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (truncation_tail _ _ d w _ _ r R (product_table_length G H N M)
      (GaussianRationalPolynomialProduct.product_canonical G H N M) hd (positive_product _ _ hD hD') hr hR
      (wide_product_cap G H N M R A A' D D' hG hH hD hD' capG capH) hw)

/-- **Cap of the truncated product** on `|w| ≤ r`, from the caps of the factors on `|w| ≤ R`. -/
theorem product_disk_cap (G H N M d r R A A' D D' : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) (hd : Γ ⊢[PRAAx] le d (N+M))
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (capG : Γ ⊢[PRAAx] diskCap G R one A D) (capH : Γ ⊢[PRAAx] diskCap H R one A' D') :
    Γ ⊢[PRAAx] diskCap (truncatedProduct G H N M d) r one (A*A'+monus (N+M) d*(A*A')) (D*D') :=
  truncated_disk_cap _ _ d _ _ r R (product_table_length G H N M)
    (GaussianRationalPolynomialProduct.product_canonical G H N M) hd (positive_product _ _ hD hD') hr hR
    (wide_product_cap G H N M R A A' D D' hG hH hD hD' capG capH)

/-- **Closeness of the truncated product** on the unit disk, at error `2^-s`. -/
theorem product_close (G H N M d s R A A' D D' : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) (hd : Γ ⊢[PRAAx] le d (N+M))
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D') (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capG : Γ ⊢[PRAAx] diskCap G R one A D) (capH : Γ ⊢[PRAAx] diskCap H R one A' D')
    (guard : Γ ⊢[PRAAx] le (monus (N+M) d*(A*A')*unit s) ((D*D')*unit (succ d))) :
    Γ ⊢[PRAAx] truncationClose (productTable G H N M) (N+M) d s :=
  truncation_close_unit _ _ d _ _ R s (product_table_length G H N M)
    (GaussianRationalPolynomialProduct.product_canonical G H N M) hd (positive_product _ _ hD hD') hR
    (wide_product_cap G H N M R A A' D D' hG hH hD hD' capG capH) guard

/-- **Overlap of truncated products.** The new pair `G'`, `H'` (degrees `N'`, `M'`, truncated to
`d'`) and the old pair `G`, `H` (truncated to `d`): factor overlaps with error `2^-(e+1+k)`,
`|G'|, |H| ≤ B` on the unit disk with `2B ≤ 2^k`, and the wide caps on `|w| ≤ R`, `2 ≤ R`, with
the guards at `2^-(e+2)`, give the change of centre of the truncated products with error `2^-e`. -/
theorem product_overlap (G' H' N' M' d' G H N M d B k e R A1 A1' D1 D1' A2 A2' D2 D2' : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ N') (hH' : Γ ⊢[PRAAx] length H' ≐ succ M')
    (hG : Γ ⊢[PRAAx] length G ≐ succ N) (hH : Γ ⊢[PRAAx] length H ≐ succ M)
    (capG' : Γ ⊢[PRAAx] diskCap G' one one B one) (capH : Γ ⊢[PRAAx] diskCap H one one B one)
    (hB : Γ ⊢[PRAAx] le (two*B) (unit k))
    (ovG : Γ ⊢[PRAAx] chartOverlap G' G (succ e+k)) (ovH : Γ ⊢[PRAAx] chartOverlap H' H (succ e+k))
    (hd' : Γ ⊢[PRAAx] le d' (N'+M')) (hd : Γ ⊢[PRAAx] le d (N+M)) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (hD1 : Γ ⊢[PRAAx] le one D1) (hD1' : Γ ⊢[PRAAx] le one D1')
    (wideG' : Γ ⊢[PRAAx] diskCap G' R one A1 D1) (wideH' : Γ ⊢[PRAAx] diskCap H' R one A1' D1')
    (hD2 : Γ ⊢[PRAAx] le one D2) (hD2' : Γ ⊢[PRAAx] le one D2')
    (wideG : Γ ⊢[PRAAx] diskCap G R one A2 D2) (wideH : Γ ⊢[PRAAx] diskCap H R one A2' D2')
    (guard' : Γ ⊢[PRAAx] le (monus (N'+M') d'*(A1*A1')*unit (succ (succ e))) ((D1*D1')*unit (succ d')))
    (guard : Γ ⊢[PRAAx] le (monus (N+M) d*(A2*A2')*unit (succ (succ e))) ((D2*D2')*unit (succ d))) :
    Γ ⊢[PRAAx] chartOverlap (truncatedProduct G' H' N' M' d') (truncatedProduct G H N M d) e :=
  truncated_overlap _ (N'+M') d' _ (N+M) d e
    (ChartDictionaryGerms.product_overlap G' H' N' M' G H N M B k (succ e) hG' hH' hG hH capG' capH hB ovG ovH)
    (product_close G' H' N' M' d' _ R A1 A1' D1 D1' hG' hH' hd' hD1 hD1' hR wideG' wideH' guard')
    (product_close G H N M d _ R A2 A2' D2 D2' hG hH hd hD2 hD2' hR wideG wideH guard)

#print axioms product_canonical
#print axioms product_tail
#print axioms product_disk_cap
#print axioms product_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorGermProduct
