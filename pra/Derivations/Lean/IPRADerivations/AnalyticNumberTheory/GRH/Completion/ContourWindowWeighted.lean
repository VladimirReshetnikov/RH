import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryGerms

/-!
# The contour sum of a weighted polynomial table around a mesh rectangle is small

Let `P` (length `N+1`) and `V` (length `e+1`) be coefficient tables with caps `|P| ≤ M` and
`|V| ≤ M'` on the disk `|w| ≤ 2L`; `V` is the weight (for the pole test, a fixed polynomial of
low degree such as the factor `s(s-1)` in the chart variable). The exact product table
`ChartDictionaryGerms.productTable P V N e` has the values `P(z)·V(z)` and the cap `M·M'`, so the
results of `ContourWindowSmall` apply to it. On a mesh `c`, `p`, `q` as there:

* `weighted_horizontal_at`, `weighted_vertical_at`: the rows of the product table sample
  `p·(P(z)·V(z))` and `q·(P(z)·V(z))` at the nodes `z = c + a·p + b·q`;
* `weighted_cap`: `|P·V| ≤ M·M'` on `|w| ≤ 2L`;
* `weighted_rectangle_small`: if `K + (x+W)·A + (y+H)·A ≤ L·E`, then

      |rectangle horizontalF verticalF x y (meshData (productTable P V N e) c p q) W H|
          ≤ H·W·16·(M·M')·A³ / (E·(L·E)²);

* `weighted_square_small`: with `T` cells per side from the node `(0, 0)` and steps of modulus at
  most `A/(T·F)`, the contour sum is at most `16·(M·M')·A³/(T·F·(L·F)²)`.

Not proved here: the caps of `P` and of the weight `V` on `|w| ≤ 2L` are hypotheses, together with
the lengths of the tables, `L ≥ 1`, `E ≥ 1`, canonicity of the steps, the bounds of the mesh and
the two order relations. No particular weight table is constructed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowWeighted

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical evaluate qmul qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open RetainedRectangleSubdivision (rectangle)
open ChartDictionaryGerms (productTable product_table_length product_table_evaluation product_disk_cap)
open ContourWindowMesh (node meshData horizontalF verticalF horizontal_at vertical_at)
open ContourWindowSmall (polynomial_rectangle_small polynomial_square_small)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A cap with the denominator `1·1` is a cap with the denominator `1`. -/
theorem cap_unit (X R S B : PTm n) (h : Γ ⊢[PRAAx] diskCap X R S B (one*one)) :
    Γ ⊢[PRAAx] diskCap X R S B one := by
  unfold diskCap
  ipra_enter [hw] with [h] using [subst_diskCap]
  exact bound_congr (.eqRefl _) (.eqRefl _) (one_mul one) (disk_cap_at _ _ _ _ _ _ h hw)

/-- The cap of the weighted table. -/
theorem weighted_cap (P N V e L M M' : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hV : Γ ⊢[PRAAx] length V ≐ succ e)
    (capP : Γ ⊢[PRAAx] diskCap P (two*L) one M one) (capV : Γ ⊢[PRAAx] diskCap V (two*L) one M' one) :
    Γ ⊢[PRAAx] diskCap (productTable P V N e) (two*L) one (M*M') one :=
  cap_unit _ _ _ _ (product_disk_cap P V N e (two*L) one M M' one one hP hV (le_refl one) (le_refl one)
    capP capV)

/-- The horizontal sample of the weighted table. -/
theorem weighted_horizontal_at (a b P N V e c p q : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hV : Γ ⊢[PRAAx] length V ≐ succ e) :
    Γ ⊢[PRAAx] ap3 horizontalF a b (meshData (productTable P V N e) c p q) ≐
      qmul p (qmul (evaluate P (node c p q a b)) (evaluate V (node c p q a b))) :=
  (horizontal_at a b (productTable P V N e) c p q).eqTrans
    (qmul_congr (.eqRefl _) (product_table_evaluation P V N e (node c p q a b) hP hV))

/-- The vertical sample of the weighted table. -/
theorem weighted_vertical_at (a b P N V e c p q : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hV : Γ ⊢[PRAAx] length V ≐ succ e) :
    Γ ⊢[PRAAx] ap3 verticalF b a (meshData (productTable P V N e) c p q) ≐
      qmul q (qmul (evaluate P (node c p q a b)) (evaluate V (node c p q a b))) :=
  (vertical_at a b (productTable P V N e) c p q).eqTrans
    (qmul_congr (.eqRefl _) (product_table_evaluation P V N e (node c p q a b) hP hV))

/-- **The contour sum of a weighted polynomial table around a mesh rectangle.** -/
theorem weighted_rectangle_small (P N V e L M M' c p q K A E x y W H : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N) (hV : Γ ⊢[PRAAx] length V ≐ succ e)
    (hL : Γ ⊢[PRAAx] le one L)
    (capP : Γ ⊢[PRAAx] diskCap P (two*L) one M one) (capV : Γ ⊢[PRAAx] diskCap V (two*L) one M' one)
    (hpc : Γ ⊢[PRAAx] canonical p) (hqc : Γ ⊢[PRAAx] canonical q) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] bounded c K E) (hp : Γ ⊢[PRAAx] bounded p A E) (hq : Γ ⊢[PRAAx] bounded q A E)
    (hhalf : Γ ⊢[PRAAx] le (two*A) (L*E))
    (room : Γ ⊢[PRAAx] le (K+((x+W)*A+(y+H)*A)) (L*E)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle horizontalF verticalF x y (meshData (productTable P V N e) c p q) W H) qzero
      (H*(W*(num 16*(M*M')*A*A*A))) (E*((L*E)*(L*E))) :=
  polynomial_rectangle_small (productTable P V N e) (N+e) L (M*M') c p q K A E x y W H
    (product_table_length P V N e) hL (weighted_cap P N V e L M M' hP hV capP capV)
    hpc hqc hE hc hp hq hhalf room

/-- **`T` cells per side, weighted.** -/
theorem weighted_square_small (P N V e L M M' c p q K A T F : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N) (hV : Γ ⊢[PRAAx] length V ≐ succ e)
    (hL : Γ ⊢[PRAAx] le one L)
    (capP : Γ ⊢[PRAAx] diskCap P (two*L) one M one) (capV : Γ ⊢[PRAAx] diskCap V (two*L) one M' one)
    (hpc : Γ ⊢[PRAAx] canonical p) (hqc : Γ ⊢[PRAAx] canonical q)
    (hT : Γ ⊢[PRAAx] le one T) (hF : Γ ⊢[PRAAx] le one F)
    (hc : Γ ⊢[PRAAx] bounded c K (T*F)) (hp : Γ ⊢[PRAAx] bounded p A (T*F))
    (hq : Γ ⊢[PRAAx] bounded q A (T*F))
    (hhalf : Γ ⊢[PRAAx] le (two*A) (L*(T*F)))
    (room : Γ ⊢[PRAAx] le (K+(T*A+T*A)) (L*(T*F))) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle horizontalF verticalF zero zero (meshData (productTable P V N e) c p q) T T) qzero
      (num 16*(M*M')*A*A*A) (T*(F*((L*F)*(L*F)))) :=
  polynomial_square_small (productTable P V N e) (N+e) L (M*M') c p q K A T F
    (product_table_length P V N e) hL (weighted_cap P N V e L M M' hP hV capP capV)
    hpc hqc hT hF hc hp hq hhalf room

#print axioms weighted_rectangle_small
#print axioms weighted_square_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowWeighted
