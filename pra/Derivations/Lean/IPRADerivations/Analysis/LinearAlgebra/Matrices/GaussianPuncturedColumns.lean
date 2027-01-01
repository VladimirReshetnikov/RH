import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumnSpan
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianPuncturedGrid

/-! # Testing matrix products on the nonzero power curve

A comparison on nonzero canonical parameters suffices, even when
the columns of the factors are dependent or have noncanonical codes. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Analysis.GaussianPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPuncturedGrid (agree coefficient)
open GaussianRationalHorner (qzero canonical subst_qzero subst_canonical subst_evaluate)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open RationalMatrixGrid (row_evaluation)
open SourceCoefficientReductionSemiRowBuffer (rowBuffer subst_rowBuffer row_buffer_length row_buffer_at)
open SpreadMatrixTrace (same row subst_same read assoc chain flip pre)
open SpreadOrthogonalProjector (product_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y A B C D m k s W N i j z : PTm n}

def punctured (X Y m W : PTm n) :=
  Fm.all (canonical (var 0) ⟶ neg (var 0 ≐ qzero) ⟶
    same (rightMap (Syn.shift X) (powerColumn (var 0) (Syn.shift W))
        (Syn.shift m) (Syn.shift W) one)
      (rightMap (Syn.shift Y) (powerColumn (var 0) (Syn.shift W))
        (Syn.shift m) (Syn.shift W) one) (Syn.shift m) one)

ipra_subst punctured [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_qzero,subst_same,
  subst_rightMap,subst_powerColumn]

theorem punctured_at (h : Γ ⊢[PRAAx] punctured X Y m W) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] neg (z ≐ qzero)) :
    Γ ⊢[PRAAx] same (rightMap X (powerColumn z W) m W one)
      (rightMap Y (powerColumn z W) m W one) m one := by
  ipra_elim h at z with [hc,hz] using [punctured,subst_canonical,subst_qzero,subst_same,
    subst_rightMap,subst_powerColumn]

theorem punctured_row (h : Γ ⊢[PRAAx] punctured X Y m (succ N)) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] agree (rowBuffer X i N) (rowBuffer Y i N) := by
  ipra_enter [hc,hz] with [h,hi] using [agree,subst_punctured,subst_rowBuffer,
    subst_evaluate,subst_canonical,subst_qzero]
  have e := read (punctured_at h hc hz) hi (le_refl one)
  exact ipra_chain [← row_evaluation _ _ _ _, ← right_map_cell _ _ _ _ _ _ _ hi (le_refl one),
    e, right_map_cell _ _ _ _ _ _ _ hi (le_refl one), row_evaluation _ _ _ _]

theorem punctured_recode (h : Γ ⊢[PRAAx] punctured X Y m W)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] recode (cell X i j) ≐ recode (cell Y i j) := by
  have hw := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  ipra_rw [hw] at h using [subst_punctured]
  have e := coefficient (row_buffer_length _ _ _) (row_buffer_length _ _ _)
    (punctured_row h hi) (Common.monus_le_self (pred W) j)
  have le := Common.le_of_lt_succ (lt_congr (.eqRefl _) hw hj)
  exact ipra_chain [← recode_congr (row_buffer_at X i _ _ le),e,recode_congr (row_buffer_at Y i _ _ le)]

theorem punctured_products
    (h : Γ ⊢[PRAAx] punctured (rightMap A B m k W) (rightMap C D m s W) m W) :
    Γ ⊢[PRAAx] same (rightMap A B m k W) (rightMap C D m s W) m W := by
  unfold same row
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_rightMap,subst_punctured]
  exact ipra_chain [← recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj),
    punctured_recode h hi hj,recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)]

/-- P fixes J applied to every nonzero canonical sample of B. -/
def fixesAway (P J B m k W : PTm n) :=
  let V := rightMap (Syn.shift J)
    (rightMap (Syn.shift B) (powerColumn (var 0) (Syn.shift W)) (Syn.shift k) (Syn.shift W) one)
    (Syn.shift m) (Syn.shift k) one
  Fm.all (canonical (var 0) ⟶ neg (var 0 ≐ qzero) ⟶
    same (rightMap (Syn.shift P) V (Syn.shift m) (Syn.shift m) one) V (Syn.shift m) one)

ipra_subst fixesAway [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_qzero,subst_same,
  subst_rightMap,subst_powerColumn]

variable {P J : PTm n}

theorem fixesAway_at (h : Γ ⊢[PRAAx] fixesAway P J B m k W)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] neg (z ≐ qzero)) :
    let V := rightMap J (rightMap B (powerColumn z W) k W one) m k one
    Γ ⊢[PRAAx] same (rightMap P V m m one) V m one := by
  dsimp only
  ipra_elim h at z with [hc,hz] using [fixesAway,subst_canonical,subst_qzero,subst_same,
    subst_rightMap,subst_powerColumn]

theorem fixesAway_product (h : Γ ⊢[PRAAx] fixesAway P J B m k W) :
    Γ ⊢[PRAAx] same (rightMap P (rightMap J B m k W) m m W) (rightMap J B m k W) m W := by
  apply punctured_products
  ipra_enter [hc,hz] with [h] using [punctured,subst_fixesAway,subst_rightMap,subst_powerColumn,
    subst_canonical,subst_qzero,subst_same]
  ipra_scope z sh Δ shifting [P,J,B,m,k,W]
  have e := assoc (Γ := Δ) J' B' (powerColumn z W') m' k' W' one
  exact ipra_chain chain [assoc _ _ _ _ _ _ _,pre P' m' e,fixesAway_at h hc hz,flip e]

#print axioms subst_fixesAway
#print axioms fixesAway_at
#print axioms fixesAway_product
#print axioms subst_punctured
#print axioms punctured_at
#print axioms punctured_row
#print axioms punctured_recode
#print axioms punctured_products

end LeanProofs.IPRA.Analysis.GaussianPowerColumn
