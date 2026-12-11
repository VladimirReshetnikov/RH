import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripExponentCoordinates
import IPRADerivations.Analysis.Geometry.Grids.GaussianSquareGrid
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-! # Square grid on the centered theta strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripGrid

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaStripExponentCoordinates (node)
open GaussianRationalHorner (ofGaussian ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq zabs_congr)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open ComplexLogarithmRemainder (code)
open RectangularGridIndex (last column row coordinate_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (b : PTm n) : PTm n := two*b
def width (b : PTm n) : PTm n := num 3*b
def height (Y b : PTm n) : PTm n := two*Y*denominator b
def origin (Y : PTm n) : PTm n := ofGaussian (code (ZT.ofNat zero) (-ZT.ofNat Y)) one
def imaginaryNumerator (Y b y : PTm n) : ZT n := ZT.ofNat y-ZT.ofNat (Y*denominator b)

theorem denominator_positive (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (denominator b) := by
  unfold denominator
  ipra_pos with [hb]

/-- The square-grid query and the signed rational strip query are the same
canonical point. The imaginary origin of the grid is `-Y`. -/
theorem point_read (Y b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianSquareGrid.coordinate (origin Y) (denominator b) x y ≐
      node x (imaginaryNumerator Y b y) (denominator b) := by
  have den := denominator_positive b hb
  ipra_gauss_eq with [den] using [GaussianSquareGrid.coordinate, origin, node, imaginaryNumerator]

theorem width_bound (Y b i : PTm n) (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b))) :
    Γ ⊢[PRAAx] le (two*column (width b) i) (num 3*denominator b) := by
  have bound := (coordinate_bounds _ _ _ hi).andE₁
  exact le_congr (.eqRefl _) (by unfold width denominator; ipra_ring) (mul_le_mul_left two bound)

/-- The original indexed grid node is read at the exact signed coordinate
used by the finite boundary estimates. -/
theorem indexed_read (Y b i : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianSquareGrid.node (origin Y) (denominator b) (width b) i ≐
      node (column (width b) i) (imaginaryNumerator Y b (row (width b) i)) (denominator b) :=
  point_read Y b (column (width b) i) (row (width b) i) hb

private theorem imaginary_cap (Y b y : PTm n) (hy : Γ ⊢[PRAAx] le y (height Y b)) :
    Γ ⊢[PRAAx] le (zabs (imaginaryNumerator Y b y)) (Y*denominator b) := by
  let H := Y*denominator b
  have e : Γ ⊢[PRAAx] zabs (imaginaryNumerator Y b y) ≐ zabs (⟨y,H⟩ : ZT n) :=
    zabs_congr (by
      unfold imaginaryNumerator
      rw [ZT.toZ_sub, ZT.toZ_ofNat, ZT.toZ_ofNat]
      rfl)
  exact le_congr e.eqSymm (.eqRefl _)
    (ad_le_of (le_congr (.eqRefl _) (by unfold height; dsimp only [H]; ipra_ring) hy)
      (le_add_left H y))

/-- The indexed mesh supplies precisely the horizontal strip width and
vertical ordinate bounds for the native Mellin parameter. -/
theorem indexed_domain (Y b i : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b))) :
    let D := denominator b
    let A := column (width b) i
    let B := imaginaryNumerator Y b (row (width b) i)
    Γ ⊢[PRAAx] le one D ⋏ (le (two*A) (num 3*D) ⋏ le (zabs B) (Y*D)) :=
  .andI (denominator_positive b hb)
    (.andI (width_bound Y b i hi) (imaginary_cap Y b _ (coordinate_bounds _ _ _ hi).andE₂))

theorem horizontal_edge_read (Y b y : PTm n)
    (hy : Γ ⊢[PRAAx] (y ≐ zero) ⋎ (y ≐ height Y b)) :
    Γ ⊢[PRAAx] zabs (imaginaryNumerator Y b y) ≐ Y*denominator b := by
  let H := Y*denominator b
  ipra_cases hy as [low, up]
  · apply Common.eq_of_sq_eq
    apply deriveNat
    rw [zabs_sq]
    simp only [imaginaryNumerator, ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    rw [natEq low]
    ipra_simps
    ring
  · apply Common.eq_of_sq_eq
    apply deriveNat
    rw [zabs_sq]
    simp only [imaginaryNumerator, ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    rw [natEq up]
    unfold height
    ipra_simps
    ring

/-- The entire indexed rectangle lies in the disk of radius `Y+2`, the
radius used when choosing the polynomial's exponential cutoff. -/
theorem node_bound (Y b i : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b))) :
    Γ ⊢[PRAAx] bounded (GaussianSquareGrid.node (origin Y) (denominator b) (width b) i)
      (Y+two) one := by
  let D := denominator b
  let A := column (width b) i
  let y := row (width b) i
  let B := imaginaryNumerator Y b y
  let z := code (ZT.ofNat A) B
  have hD := denominator_positive b hb
  have dims := coordinate_bounds _ _ _ hi
  have a : Γ ⊢[PRAAx] le A (two*D) :=
    le_trans dims.andE₁ (by dsimp only [width, D, denominator]; ipra_le!)
  have c := imaginary_cap Y b y dims.andE₂
  have shape : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq z ≐ A*A+zabs B*zabs B := by
    apply deriveNat
    simp only [z, ComplexLogarithmRemainder.normSq_eval, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul]
    have sq := zabs_sq (Γ := Γ) B
    simp [zabs, LeanProofs.IPRA.Probability.Variance.ad, Q.mk_mul, map_mul] at sq
    rw [sq]
    ring
  have paid : Γ ⊢[PRAAx] le (A*A+zabs B*zabs B) (((Y+two)*(Y+two))*(D*D)) := by
    exact le_trans (add_le_add₂ (sq_le_sq a) (sq_le_sq c)) (by ipra_le!)
  have body := bounded_of_cleared (Γ := Γ) _ _ D (Y+two) one hD (le_refl one)
    (ofGaussian_represents z D hD)
    (le_congr ((congrMul (.eqRefl _) shape).eqTrans (by ipra_ring)).eqSymm (.eqRefl _) paid)
  exact GaussianRationalReciprocal.bound_congr (indexed_read Y b i hb).eqSymm (.eqRefl _) (.eqRefl _) body

#print axioms indexed_read
#print axioms horizontal_edge_read
#print axioms node_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripGrid
