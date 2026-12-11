import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMellinAffinePower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightGammaChart

/-! The ordinary right Mellin parameter has the same centered argument
as the native strip grid on its right edge. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightVertex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open GaussianGammaEulerHeadShift (shifted)
open RectangularGridIndex (column row index at_index)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryRightGammaChart (phaseShift)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripGrid (origin denominator width height imaginaryNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal ordinary parameter (2+iB/D) gives the centered
query (3/2+iB/D) for the stored right-edge polynomial. -/
theorem centered_read (A D : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (right : Γ ⊢[PRAAx] two*A ≐ num 3*D) :
    Γ ⊢[PRAAx] centered (shifted (phaseShift D B) D) D ≐ node A B D := by
  ipra_gauss_eq with [hD, right] using [centered, shifted, phaseShift, node,
    GaussianGammaEulerHeadLower.translated]

/-- At an indexed right-edge vertex the sampled ordinary argument and the
actual strip-grid node are exactly the same rational point. -/
theorem indexed_right (Y b i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (right : Γ ⊢[PRAAx] column (width b) i ≐ width b) :
    let D := denominator b
    let B := imaginaryNumerator Y b (row (width b) i)
    Γ ⊢[PRAAx] centered (shifted (phaseShift D B) D) D ≐
      GaussianSquareGrid.node (origin Y) D (width b) i := by
  intro D B
  have a : Γ ⊢[PRAAx] two*column (width b) i ≐ num 3*D :=
    (congrMul (.eqRefl two) right).eqTrans (by unfold D width denominator; ipra_ring)
  exact (centered_read (column (width b) i) D B (TwistThetaStripGrid.denominator_positive b hb) a).eqTrans
    (TwistThetaStripGrid.indexed_read Y b i hb).eqSymm

/-- The right vertex at any row, including the two corners, carries the
exact ordinate required by the ordinary Gamma comparison. -/
theorem right_at_row (Y b y : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le y (height Y b)) :
    let D := denominator b
    let B := imaginaryNumerator Y b y
    let i := index (width b) (width b) y
    Γ ⊢[PRAAx] le (zabs B) (Y*D) ⋏
      (centered (shifted (phaseShift D B) D) D ≐ GaussianSquareGrid.node (origin Y) D (width b) i) := by
  intro D B i
  have hW := le_refl (Γ := Γ) (width b)
  ipra_rcases (at_index (width b) (height Y b) (width b) y hW hy) as ⟨inGrid, col, rowRead⟩
  have domain := TwistThetaStripGrid.indexed_domain Y b i hb inGrid
  have ord : Γ ⊢[PRAAx] zabs (imaginaryNumerator Y b (row (width b) i)) ≐ zabs B := by
    apply zabs_congr
    unfold B imaginaryNumerator
    simp only [ZT.toZ_sub, ZT.toZ_ofNat]
    rw [natEq rowRead]
  have widthRead : Γ ⊢[PRAAx] two*width b ≐ num 3*D := by unfold D width denominator; ipra_ring
  have query := centered_read (width b) D B domain.andE₁ widthRead
  have point := TwistThetaStripGrid.point_read Y b (width b) y hb
  have vertex := GaussianSquareGrid.node_at_index (origin Y) D (width b) (height Y b) (width b) y hW hy
  exact .andI (le_congr ord (.eqRefl _) domain.andE₂.andE₂)
    (query.eqTrans (point.eqSymm.eqTrans vertex.andE₂.eqSymm))

#print axioms centered_read
#print axioms indexed_right
#print axioms right_at_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightVertex
