import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixGrid

/-! # A fixed image on power columns

A matrix fixing A applied to each evaluation of B fixes the entire
product A B. Reconstruct the coefficients of individual rows by
interpolation. Products have canonical entries, so the conclusion
holds as a code equality without hypotheses on the input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRowBuffer
  (rowBuffer subst_rowBuffer row_buffer_length row_buffer_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace
  (same row subst_same read right_map_code pre assoc flip chain)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (product_canonical)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal)
open GaussianRationalHorner (subst_evaluate)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open RationalMatrixGrid (row_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A B X Y m k s W N i j : PTm n}

/-- Two matrices agree on every column of successive powers. -/
def samePowers (X Y m W : PTm n) :=
  Fm.all (same (rightMap (Syn.shift X) (powerColumn (var 0) (Syn.shift W))
      (Syn.shift m) (Syn.shift W) one)
    (rightMap (Syn.shift Y) (powerColumn (var 0) (Syn.shift W))
      (Syn.shift m) (Syn.shift W) one) (Syn.shift m) one)

ipra_subst samePowers [Syn.subst_shift,Syn.shift_subst,subst_same,subst_rightMap,subst_powerColumn]

theorem samePowers_at (z : PTm n) (h : Γ ⊢[PRAAx] samePowers X Y m W) :
    Γ ⊢[PRAAx] same (rightMap X (powerColumn z W) m W one)
      (rightMap Y (powerColumn z W) m W one) m one := by
  ipra_elim h at z using [samePowers,subst_same,subst_rightMap,subst_powerColumn]

theorem row_grid (h : Γ ⊢[PRAAx] samePowers X Y m (succ N)) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] gridEqual (rowBuffer X i N) (rowBuffer Y i N) N := by
  ipra_enter [_ht] with [h,hi] using [gridEqual,subst_samePowers,subst_rowBuffer,
    subst_evaluate,subst_gridPoint]
  have e := read (samePowers_at (gridPoint (var 0)) h) hi (le_refl one)
  exact ipra_chain [(row_evaluation _ _ _ _).eqSymm, (right_map_cell _ _ _ _ _ _ _ hi
    (le_refl one)).eqSymm, e, right_map_cell _ _ _ _ _ _ _ hi (le_refl one), row_evaluation _ _ _ _]

/-- With arbitrary input codes interpolation recovers their canonical values. -/
theorem recode_at (h : Γ ⊢[PRAAx] samePowers X Y m W)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] recode (cell X i j) ≐ recode (cell Y i j) := by
  have hw := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  ipra_rw [hw] at h using [subst_samePowers]
  have e := coefficient_recode_equal _ _ _ _ (row_buffer_length _ _ _) (row_buffer_length _ _ _)
    (row_grid h hi) (Common.monus_le_self (pred W) j)
  have le := Common.le_of_lt_succ (lt_congr (.eqRefl _) hw hj)
  exact (recode_congr (row_buffer_at X i _ _ le)).eqSymm.eqTrans
    (e.eqTrans (recode_congr (row_buffer_at Y i _ _ le)))

theorem same_products (h : Γ ⊢[PRAAx] samePowers (rightMap A B m k W) (rightMap X Y m s W) m W) :
    Γ ⊢[PRAAx] same (rightMap A B m k W) (rightMap X Y m s W) m W := by
  unfold same row
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_rightMap,subst_samePowers]
  exact (recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)).eqSymm.eqTrans
    ((recode_at h hi hj).eqTrans (recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)))

/-- For every z, the column A (B (1,z,...)) is fixed by P. -/
def fixesPowers (P A B m k W : PTm n) :=
  let v := rightMap (Syn.shift A)
    (rightMap (Syn.shift B) (powerColumn (var 0) (Syn.shift W)) (Syn.shift k) (Syn.shift W) one)
    (Syn.shift m) (Syn.shift k) one
  Fm.all (same (rightMap (Syn.shift P) v (Syn.shift m) (Syn.shift m) one) v (Syn.shift m) one)

ipra_subst fixesPowers [Syn.subst_shift,Syn.shift_subst,subst_same,subst_rightMap,subst_powerColumn]

theorem fixesPowers_at (z : PTm n) (h : Γ ⊢[PRAAx] fixesPowers P A B m k W) :
    let v := rightMap A (rightMap B (powerColumn z W) k W one) m k one
    Γ ⊢[PRAAx] same (rightMap P v m m one) v m one := by
  dsimp only
  ipra_elim h at z using [fixesPowers,subst_same,subst_rightMap,subst_powerColumn]

theorem fixes_product (h : Γ ⊢[PRAAx] fixesPowers P A B m k W) :
    Γ ⊢[PRAAx] same (rightMap P (rightMap A B m k W) m m W) (rightMap A B m k W) m W := by
  apply same_products
  unfold samePowers
  refine .allI ?_
  have hs := h.shift
  simp only [Fm.shift,Syn.shift,subst_fixesPowers,subst_rightMap] at hs ⊢
  ipra_scope z sh Δ shifting [P,A,B,m,k,W]
  have e := assoc (Γ := Δ) A' B' (powerColumn z W') m' k' W' one
  exact chain (assoc _ _ _ _ _ _ _) (chain (pre P' m' e) (chain (fixesPowers_at z hs) (flip e)))

theorem fixes_product_code (h : Γ ⊢[PRAAx] fixesPowers P A B m k W) :
    Γ ⊢[PRAAx] rightMap P (rightMap A B m k W) m m W ≐ rightMap A B m k W :=
  right_map_code (fixes_product h)

#print axioms subst_samePowers
#print axioms samePowers_at
#print axioms row_grid
#print axioms recode_at
#print axioms same_products
#print axioms subst_fixesPowers
#print axioms fixesPowers_at
#print axioms fixes_product
#print axioms fixes_product_code

end LeanProofs.IPRA.Analysis.GaussianPowerColumn
