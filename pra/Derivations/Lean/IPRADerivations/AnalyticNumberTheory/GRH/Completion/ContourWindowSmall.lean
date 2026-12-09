import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowGreen

/-!
# The contour sum of a polynomial table around a mesh rectangle is small

Let `P` be a coefficient table of length `d+1` with the cap `|P| ≤ M` on the disk `|w| ≤ 2L`
(`diskCap P (2L) 1 M 1`, `L ≥ 1`). Let `c` be a base point and `p`, `q` canonical steps with
`|c| ≤ K/E`, `|p| ≤ A/E`, `|q| ≤ A/E`, `E ≥ 1`, `2·A ≤ L·E`. The rows
`ContourWindowMesh.horizontalF`, `verticalF` with the datum `meshData P c p q` sample
`p·P(z)` and `q·P(z)` at the nodes `z = c + a·p + b·q`, and
`rectangle horizontalF verticalF x y (meshData P c p q) W H` is the left-endpoint contour sum of
`P` around the mesh rectangle with lower left node `(x, y)`, `W` cells wide and `H` cells high.

* `strip_small`: for a strip of height one, if `K + (x+W)·A + y·A ≤ L·E`, the contour sum is at
  most `W·16·M·A³/(E·(L·E)²)`.
* `polynomial_rectangle_small`: if `K + (x+W)·A + (y+H)·A ≤ L·E` (the rectangle lies in the disk
  `|z| ≤ L`), then

      |rectangle horizontalF verticalF x y (meshData P c p q) W H| ≤ H·W·16·M·A³ / (E·(L·E)²).

* `polynomial_square_small`: with `T` cells per side from the node `(0, 0)` and steps of modulus at
  most `A/(T·F)` (side length at most `len = A/F`), the contour sum is at most
  `16·M·A³/(T·F·(L·F)²)`, that is `16·M·len·(len/L)²/T`.

The proof sums the cells (`ContourWindowGreen.row_small`, `column_small`: the interior sides cancel
exactly) and bounds each cell by two first-order Taylor remainders (`ContourWindowCell.cell_small`).
The continuous statement behind it is that the contour integral of a polynomial around a closed
contour is `0`; here no primitive and no integral occur.

Not proved here: nothing beyond the displayed hypotheses (the length of the table, `L ≥ 1`,
`E ≥ 1`, the cap on `|w| ≤ 2L`, canonicity of the two steps, the three bounds of the mesh, and
the two order relations). The agreement of these samples with the samples of another function at
the nodes is not addressed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowSmall

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical positive_product qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open FinitePolePilotChain (diskCap subst_diskCap)
open RetainedRectangleSubdivision (rectangle subst_rectangle)
open ContourWindowMesh (meshData horizontalF verticalF subst_meshData)
open ContourWindowCell (cell_small)
open ContourWindowGreen (rowCells columnCells row_small column_small)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The denominator of the cell bound is positive. -/
theorem denominator_positive (L E : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le one (E*((L*E)*(L*E))) :=
  positive_product _ _ hE
    (positive_product _ _ (positive_product _ _ hL hE) (positive_product _ _ hL hE))

/-- **A strip of cells.** -/
theorem strip_small (P d L M c p q K A E x y W : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ d) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (hpc : Γ ⊢[PRAAx] canonical p) (hqc : Γ ⊢[PRAAx] canonical q) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] bounded c K E) (hp : Γ ⊢[PRAAx] bounded p A E) (hq : Γ ⊢[PRAAx] bounded q A E)
    (hhalf : Γ ⊢[PRAAx] le (two*A) (L*E))
    (room : Γ ⊢[PRAAx] le (K+((x+W)*A+y*A)) (L*E)) :
    Γ ⊢[PRAAx] distanceBounded (rectangle horizontalF verticalF x y (meshData P c p q) W one) qzero
      (W*(num 16*M*A*A*A)) (E*((L*E)*(L*E))) := by
  refine row_small horizontalF verticalF x y (meshData P c p q) W (num 16*M*A*A*A) _
    (denominator_positive L E hL hE) ?_
  unfold rowCells
  ipra_enter [hi] with [hP,hL,cap,hpc,hqc,hE,hc,hp,hq,hhalf,room] using [subst_length,subst_diskCap,
    subst_rectangle,subst_meshData,LeanProofs.IPRA.PTm.subst_num,LeanProofs.IPRA.PTm.subst_add,
    LeanProofs.IPRA.PTm.subst_mul,LeanProofs.ConciseIPRA.PTm.subst_succ,
    LeanProofs.ConciseIPRA.PTm.subst_zero]
  exact cell_small _ _ _ _ _ _ _ _ _ _ _ _ hP hL cap hpc hqc hE hc hp hq hhalf
    (le_trans (add_le_add_left _ (add_le_add_right _ (mul_le_mul_right _
      (add_le_add_left _ (le_of_lt hi))))) room)

/-- **The contour sum of a polynomial table around a mesh rectangle.** -/
theorem polynomial_rectangle_small (P d L M c p q K A E x y W H : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ d) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (hpc : Γ ⊢[PRAAx] canonical p) (hqc : Γ ⊢[PRAAx] canonical q) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] bounded c K E) (hp : Γ ⊢[PRAAx] bounded p A E) (hq : Γ ⊢[PRAAx] bounded q A E)
    (hhalf : Γ ⊢[PRAAx] le (two*A) (L*E))
    (room : Γ ⊢[PRAAx] le (K+((x+W)*A+(y+H)*A)) (L*E)) :
    Γ ⊢[PRAAx] distanceBounded (rectangle horizontalF verticalF x y (meshData P c p q) W H) qzero
      (H*(W*(num 16*M*A*A*A))) (E*((L*E)*(L*E))) := by
  refine column_small horizontalF verticalF x y (meshData P c p q) W H (W*(num 16*M*A*A*A)) _
    (denominator_positive L E hL hE) ?_
  unfold columnCells
  ipra_enter [hj] with [hP,hL,cap,hpc,hqc,hE,hc,hp,hq,hhalf,room] using [subst_length,subst_diskCap,
    subst_rectangle,subst_meshData,LeanProofs.IPRA.PTm.subst_num,LeanProofs.IPRA.PTm.subst_add,
    LeanProofs.IPRA.PTm.subst_mul,LeanProofs.ConciseIPRA.PTm.subst_succ,
    LeanProofs.ConciseIPRA.PTm.subst_zero]
  exact strip_small _ _ _ _ _ _ _ _ _ _ _ _ _ hP hL cap hpc hqc hE hc hp hq hhalf
    (le_trans (add_le_add_left _ (add_le_add_left _ (mul_le_mul_right _
      (add_le_add_left _ (le_of_lt hj))))) room)

/-- **`T` cells per side.** Steps of modulus at most `A/(T·F)` and `T` cells per side from the
node `(0, 0)`: the contour sum is at most `16·M·A³/(T·F·(L·F)²)`. -/
theorem polynomial_square_small (P d L M c p q K A T F : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ d) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (hpc : Γ ⊢[PRAAx] canonical p) (hqc : Γ ⊢[PRAAx] canonical q)
    (hT : Γ ⊢[PRAAx] le one T) (hF : Γ ⊢[PRAAx] le one F)
    (hc : Γ ⊢[PRAAx] bounded c K (T*F)) (hp : Γ ⊢[PRAAx] bounded p A (T*F))
    (hq : Γ ⊢[PRAAx] bounded q A (T*F))
    (hhalf : Γ ⊢[PRAAx] le (two*A) (L*(T*F)))
    (room : Γ ⊢[PRAAx] le (K+(T*A+T*A)) (L*(T*F))) :
    Γ ⊢[PRAAx] distanceBounded (rectangle horizontalF verticalF zero zero (meshData P c p q) T T) qzero
      (num 16*M*A*A*A) (T*(F*((L*F)*(L*F)))) := by
  have hE : Γ ⊢[PRAAx] le one (T*F) := positive_product _ _ hT hF
  have hLF : Γ ⊢[PRAAx] le one (L*F) := positive_product _ _ hL hF
  have raw := polynomial_rectangle_small P d L M c p q K A (T*F) zero zero T T hP hL cap hpc hqc hE
    hc hp hq hhalf (le_congr (by ipra_ring) (.eqRefl _) room)
  exact distance_radius_mono _ _ _ _ _ _ (denominator_positive L (T*F) hL hE)
    (positive_product _ _ hT (positive_product _ _ hF (positive_product _ _ hLF hLF)))
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) raw

#print axioms polynomial_rectangle_small
#print axioms polynomial_square_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowSmall
