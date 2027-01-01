import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPuncturedColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.OffsetOrder

/-! # Removing a monomial from an integral power-column identity

Translate the coefficient columns by the degree of the monomial. After
padding both tables to the same width, comparison off zero identifies the
translated coefficients. No lower bound on either width is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCell (isIntCell_congr)
open GaussianIntegerCells (integerRect integerRow subst_integerRect integerRect_at
  integerRect_rightMap integerRect_of_same isIntCell_delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table delta subst_delta)
open GaussianRationalHorner (canonical qzero subst_canonical subst_qzero)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (power_add)
open GaussianRationalReciprocal (power subst_power power_zero power_canonical)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at
  matScale subst_matScale matScale_at matScale_one matId subst_matId matId_at
  rightMap_id_left_at rightMap_id_right_at rightMap_scale_right rightMap_canonical)
open SpreadMatrixTrace (same row subst_same assoc pre chain flip)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y m W L R c i j z : PTm n}

private def windowBody : PTm 3 := delta (var 2 + var 0) (var 1)

/-- The rectangular matrix that reads the powers from degree c to c + W − 1. -/
def window (c W R : PTm n) := table windowBody W R c

ipra_subst window [subst_table]

theorem window_at (c : PTm n) (hi : Γ ⊢[PRAAx] lt i W) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] cell (window c W R) i j ≐ delta (c + i) j := by
  ipra_table hi hj [windowBody,subst_delta]

theorem window_integer (c W R : PTm n) : Γ ⊢[PRAAx] integerRect (window c W R) W R := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_window,subst_cell]
  exact isIntCell_congr (window_at _ hi hj).eqSymm (isIntCell_delta _ _)

private theorem shifted_delta (c i j : PTm n) :
    Γ ⊢[PRAAx] delta (c + i) (c + j) ≐ delta i j := by
  ipra_cases eq_or_ne i j as [e,ne]
  · exact (delta_equal _ _ (congrAdd (.eqRefl c) e)).eqTrans (delta_equal _ _ e).eqSymm
  · exact (delta_unequal _ _ (.impI (ne.wk.impE (add_left_cancel Prf.hyp0)))).eqTrans
      (delta_unequal _ _ ne).eqSymm

theorem window_coefficient (X : PTm n) (hr : Γ ⊢[PRAAx] le (c + W) R)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (rightMap X (window c W R) m W R) i (c + j) ≐ recode (cell X i j) := by
  have h := lt_of_lt_of_le (Order.add_lt_add_left c hj) hr
  refine (right_map_cell _ _ _ _ _ _ _ hi h).eqTrans (Prf.eqTrans ?_
    ((right_map_cell X (matId W) _ _ _ _ _ hi hj).eqSymm.eqTrans
      (rightMap_id_right_at _ _ _ _ _ hi hj)))
  ipra_qsum_congr [hk] with [hj,h] using [scalarDot,subst_scalarData,subst_window,subst_matId]
  exact ipra_chain [scalar_body_at _ _ _ _ _,
    qmul_congr (.eqRefl _) (ipra_chain [window_at _ hk h,shifted_delta _ _ _,← matId_at _ _ _ hk hj]),
    ← scalar_body_at _ _ _ _ _]

theorem window_read (A : PTm n) (hr : Γ ⊢[PRAAx] le (c + W) R) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] cell (rightMap (window c W R) A W R one) i zero ≐ recode (cell A (c + i) zero) := by
  have h := lt_of_lt_of_le (Order.add_lt_add_left c hi) hr
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans (Prf.eqTrans ?_
    ((right_map_cell (matId R) A _ _ _ _ _ h (le_refl one)).eqSymm.eqTrans
      (rightMap_id_left_at _ _ _ _ _ h (le_refl one))))
  ipra_qsum_congr [hk] with [hi,h] using [scalarDot,subst_scalarData,subst_window,subst_matId]
  exact ipra_chain [scalar_body_at _ _ _ _ _,
    qmul_congr ((window_at _ hi hk).eqTrans (matId_at _ _ _ h hk).eqSymm) (.eqRefl _),
    ← scalar_body_at _ _ _ _ _]

theorem window_powers (z : PTm n) (hr : Γ ⊢[PRAAx] le (c + W) R) :
    Γ ⊢[PRAAx] same (rightMap (window c W R) (powerColumn z R) W R one)
      (matScale (power z c) (powerColumn z W) W one) W one := by
  unfold same row
  ipra_enter [hi,hj] with [hr] using [subst_cell,subst_rightMap,subst_window,subst_powerColumn,
    subst_matScale,subst_power]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact ipra_chain [window_read _ hr hi,
    recode_congr (power_column_at _ _ _ (lt_of_lt_of_le (Order.add_lt_add_left _ hi) hr)),
    recode_eq _ (power_canonical _ _),power_add _ _ _,
    ← qmul_congr (.eqRefl _) (power_column_at _ _ _ hi),← matScale_at _ _ _ _ _ _ hi (le_refl one)]

theorem padded_evaluation (X m z : PTm n) (hr : Γ ⊢[PRAAx] le (c + W) R) :
    Γ ⊢[PRAAx] same (rightMap (rightMap X (window c W R) m W R) (powerColumn z R) m R one)
      (matScale (power z c) (rightMap X (powerColumn z W) m W one) m one) m one :=
  ipra_chain chain [assoc _ _ _ _ _ _ _,pre X m (window_powers z hr),rightMap_scale_right _ _ _ _ _ _]

theorem padded_evaluation_zero (X m z : PTm n) (hr : Γ ⊢[PRAAx] le W R) :
    Γ ⊢[PRAAx] same (rightMap (rightMap X (window zero W R) m W R) (powerColumn z R) m R one)
      (rightMap X (powerColumn z W) m W one) m one := by
  have e := padded_evaluation X m z (le_congr (zero_add W).eqSymm (.eqRefl _) hr)
  ipra_rw [power_zero] at e using [subst_same,subst_matScale,subst_power]
  exact chain e (matScale_one _ _ _ (rightMap_canonical _ _ _ _ _))

def shiftedAway (X Y m W L c : PTm n) :=
  Fm.all (canonical (var 0) ⟶ neg (var 0 ≐ qzero) ⟶
    same (matScale (power (var 0) (Syn.shift c))
      (rightMap (Syn.shift X) (powerColumn (var 0) (Syn.shift W))
        (Syn.shift m) (Syn.shift W) one) (Syn.shift m) one)
      (rightMap (Syn.shift Y) (powerColumn (var 0) (Syn.shift L))
        (Syn.shift m) (Syn.shift L) one) (Syn.shift m) one)

ipra_subst shiftedAway [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_qzero,subst_same,
  subst_matScale,subst_power,subst_rightMap,subst_powerColumn]

theorem shiftedAway_at (h : Γ ⊢[PRAAx] shiftedAway X Y m W L c) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] neg (z ≐ qzero)) :
    Γ ⊢[PRAAx] same (matScale (power z c) (rightMap X (powerColumn z W) m W one) m one)
      (rightMap Y (powerColumn z L) m L one) m one := by
  ipra_elim h at z with [hc,hz] using [shiftedAway,subst_canonical,subst_qzero,subst_same,
    subst_matScale,subst_power,subst_rightMap,subst_powerColumn]

theorem shifted_coefficients (h : Γ ⊢[PRAAx] shiftedAway X Y m W L c)
    (hr : Γ ⊢[PRAAx] le (c + W) R) (hl : Γ ⊢[PRAAx] le L R) :
    Γ ⊢[PRAAx] same (rightMap X (window c W R) m W R)
      (rightMap Y (window zero L R) m L R) m R := by
  apply punctured_products
  ipra_enter [hc,hz] with [h,hr,hl] using [punctured,subst_shiftedAway,subst_canonical,subst_qzero,
    subst_same,subst_rightMap,subst_powerColumn,subst_window]
  exact ipra_chain chain with flip [padded_evaluation _ _ _ hr,shiftedAway_at h hc hz,
    ← padded_evaluation_zero _ _ _ hl]

theorem integerRect_of_window (hX : Γ ⊢[PRAAx] canonicalCells X m W)
    (hr : Γ ⊢[PRAAx] le (c + W) R)
    (h : Γ ⊢[PRAAx] integerRect (rightMap X (window c W R) m W R) m R) :
    Γ ⊢[PRAAx] integerRect X m W := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [hX,hr,h] using [subst_canonicalCells,subst_integerRect,
    subst_rightMap,subst_window,subst_cell]
  exact isIntCell_congr ((window_coefficient _ hr hi hj).eqTrans (recode_eq _ (canonical_at hX hi hj)))
    (integerRect_at h hi (lt_of_lt_of_le (Order.add_lt_add_left _ hj) hr))

theorem integerRect_of_shiftedAway (hX : Γ ⊢[PRAAx] canonicalCells X m W)
    (hY : Γ ⊢[PRAAx] integerRect Y m L) (h : Γ ⊢[PRAAx] shiftedAway X Y m W L c) :
    Γ ⊢[PRAAx] integerRect X m W :=
  integerRect_of_window hX (le_add_right (c + W) L)
    (integerRect_of_same (shifted_coefficients h (le_add_right _ _) (le_add_left _ _))
      (integerRect_rightMap hY (window_integer _ _ _)))

#print axioms subst_window
#print axioms window_at
#print axioms window_integer
#print axioms shifted_delta
#print axioms window_coefficient
#print axioms window_read
#print axioms window_powers
#print axioms padded_evaluation
#print axioms padded_evaluation_zero
#print axioms subst_shiftedAway
#print axioms shiftedAway_at
#print axioms shifted_coefficients
#print axioms integerRect_of_window
#print axioms integerRect_of_shiftedAway

end LeanProofs.IPRA.Analysis.GaussianPowerColumn
