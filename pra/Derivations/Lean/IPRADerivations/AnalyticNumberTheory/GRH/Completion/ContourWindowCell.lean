import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleSubdivision

/-!
# The contour sum of a table around one mesh cell

Let `P` be a coefficient table of length `d+1` with the cap `|P| ≤ M` on the disk `|w| ≤ 2L`
(`diskCap P (2L) 1 M 1`, `L ≥ 1`), and let `c`, `p`, `q` be a mesh as in `ContourWindowMesh`
(canonical steps, `|c| ≤ K/E`, `|p| ≤ A/E`, `|q| ≤ A/E`, `E ≥ 1`). The left-endpoint contour sum
around the cell with corner `z = node (x, y)` is

    p·P(z) - p·P(z+q) + q·P(z+p) - q·P(z)
      = q·(P(z+p) - P(z) - p·S) - p·(P(z+q) - P(z) - q·S)        for every `S`

(`cell_identity`: the terms `±p·q·S` cancel). With `S = ContourWindowTaylor.tangent P d z L 1` both
brackets are first-order Taylor remainders (`ContourWindowTaylor.disk_second_order`), hence

* `cell_small`: if `2·A ≤ L·E` (the steps are at most `L/2`) and `K + x·A + y·A ≤ L·E` (the corner
  lies in the disk `|z| ≤ L`), then

      |rectangle horizontalF verticalF x y (meshData P c p q) 1 1| ≤ 16·M·A³ / (E·(L·E)²).

No primitive of `P` is used.

Not proved here: nothing beyond the displayed hypotheses (the length of the table, `L ≥ 1`,
`E ≥ 1`, the cap, canonicity of the steps, the three bounds of the mesh, and the two order
relations).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowCell

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open FinitePolePilotChain (diskCap)
open RetainedRectangleSubdivision (rectangle segment segmentBody segmentData segment_at)
open ContourWindowTaylor (tangent disk_second_order)
open ContourWindowMesh (node meshData horizontalF verticalF horizontal_at vertical_at node_canonical
  node_step_first node_step_second node_bounded)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A side of one cell is its left-endpoint sample. -/
theorem segment_one (f : PR 3) (a b u : PTm n) :
    Γ ⊢[PRAAx] segment f a b u one ≐ qadd qzero (ap3 f a b u) :=
  (GaussianRationalFiniteSum.sum_succ (segmentBody f) zero (segmentData a b u)).eqTrans
    (qadd_congr (GaussianRationalFiniteSum.sum_zero _ _)
      ((segment_at f a b u zero).eqTrans (congrAp3 f (add_zero a) (.eqRefl b) (.eqRefl u))))

/-- The contour sum around one cell as a combination of two first-order remainders, for an
arbitrary tangent `S`. Here `U`, `T`, `R` are the values at the corner, at the upper corner and
at the right corner. -/
theorem cell_identity (p q U T R S : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul q (qsub (qsub R U) (qmul p S)))
        (qnegative (qmul p (qsub (qsub T U) (qmul q S)))) ≐
      qsub (qsub (qadd (qsub (qadd qzero (qmul p U)) (qadd qzero (qmul p T)))
        (qadd qzero (qmul q R))) (qadd qzero (qmul q U))) qzero := by
  ipra_gauss_eq

/-- **One cell.** The contour sum of `P` around the mesh cell with corner `node (x, y)` is at
most `16·M·A³/(E·(L·E)²)`. -/
theorem cell_small (P d L M c p q K A E x y : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ d) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (hpc : Γ ⊢[PRAAx] canonical p) (hqc : Γ ⊢[PRAAx] canonical q) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] bounded c K E) (hp : Γ ⊢[PRAAx] bounded p A E) (hq : Γ ⊢[PRAAx] bounded q A E)
    (hhalf : Γ ⊢[PRAAx] le (two*A) (L*E))
    (room : Γ ⊢[PRAAx] le (K+(x*A+y*A)) (L*E)) :
    Γ ⊢[PRAAx] distanceBounded (rectangle horizontalF verticalF x y (meshData P c p q) one one) qzero
      (num 16*M*A*A*A) (E*((L*E)*(L*E))) := by
  let u := meshData P c p q
  let z := node c p q x y
  let zh := node c p q (x+one) y
  let zv := node c p q x (y+one)
  let S := tangent P d z L one
  have hz : Γ ⊢[PRAAx] bounded z L one :=
    bounded_radius_mono z (K+(x*A+y*A)) E L one hE (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) room) (node_bounded c p q x y K A E hE hc hp hq)
  have zc : Γ ⊢[PRAAx] canonical z := node_canonical c p q x y
  have dh : Γ ⊢[PRAAx] qsub zh z ≐ p := node_step_first c p q x y hpc
  have dv : Γ ⊢[PRAAx] qsub zv z ≐ q := node_step_second c p q x y hqc
  have rh := disk_second_order P d L M z zh A E hP hL cap hz zc (node_canonical c p q (x+one) y) hE
    (bound_congr dh.eqSymm (.eqRefl _) (.eqRefl _) hp) hhalf
  have rv := disk_second_order P d L M z zv A E hP hL cap hz zc (node_canonical c p q x (y+one)) hE
    (bound_congr dv.eqSymm (.eqRefl _) (.eqRefl _) hq) hhalf
  have rh' : Γ ⊢[PRAAx] bounded (qsub (qsub (evaluate P zh) (evaluate P z)) (qmul p S))
      (num 8*M*A*A) ((L*E)*(L*E)) :=
    bound_congr (qsub_congr (.eqRefl _) (qmul_congr dh (.eqRefl _))) (.eqRefl _) (.eqRefl _) rh
  have rv' : Γ ⊢[PRAAx] bounded (qsub (qsub (evaluate P zv) (evaluate P z)) (qmul q S))
      (num 8*M*A*A) ((L*E)*(L*E)) :=
    bound_congr (qsub_congr (.eqRefl _) (qmul_congr dv (.eqRefl _))) (.eqRefl _) (.eqRefl _) rv
  have hLE : Γ ⊢[PRAAx] le one (L*E) := positive_product _ _ hL hE
  have hQ : Γ ⊢[PRAAx] le one ((L*E)*(L*E)) := positive_product _ _ hLE hLE
  have hD : Γ ⊢[PRAAx] le one (E*((L*E)*(L*E))) := positive_product _ _ hE hQ
  have t₁ := bounded_product q _ A E _ _ hE hQ hq rh'
  have t₂ := bounded_product p _ A E _ _ hE hQ hp rv'
  have total := bounded_sum_same _ _ _ _ _ hD t₁ (bounded_negative _ _ _ hD t₂)
  have rect := qsub_congr (qadd_congr (qsub_congr
    ((segment_one (Γ := Γ) horizontalF x y u).eqTrans (qadd_congr (.eqRefl _) (horizontal_at x y P c p q)))
    ((segment_one (Γ := Γ) horizontalF x (y+one) u).eqTrans
      (qadd_congr (.eqRefl _) (horizontal_at x (y+one) P c p q))))
    ((segment_one (Γ := Γ) verticalF y (x+one) u).eqTrans
      (qadd_congr (.eqRefl _) (vertical_at (x+one) y P c p q))))
    ((segment_one (Γ := Γ) verticalF y x u).eqTrans (qadd_congr (.eqRefl _) (vertical_at x y P c p q)))
  exact bound_congr ((cell_identity p q (evaluate P z) (evaluate P zv) (evaluate P zh) S).eqTrans
    (qsub_congr rect.eqSymm (.eqRefl _))) (by ipra_ring) (.eqRefl _) total

#print axioms cell_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowCell
