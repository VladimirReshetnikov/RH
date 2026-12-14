import IPRADerivations.Algebra.FiniteSeries.Coefficients
import IPRADerivations.Combinatorics.BinomialIdentities

/-!
# Binomial expansion for finite series coefficients

Pascal's recurrence combines neighboring products of powers. Multiplying
a partial row leaves one extra term from its last cell. At the end of the
row this is exactly the last cell of the next expansion.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product A^i B^j before applying a binomial coefficient. -/
def powerPair (q F R S A B i j : PTm n) :=
  coeffMul q F R S (coeffPower q F R S A i) (coeffPower q F R S B j)
omit [Coefficients] in
ipra_subst powerPair [subst_coeffMul,subst_coeffPower]

theorem pair_first (q F R S A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (powerPair q F R S A B i j) A ≐ powerPair q F R S A B (succ i) j := by
  unfold powerPair
  ipra_rw [coeff_power_succ] using [subst_coeffMul]
  refine (coeff_mul_assoc q F R S _ _ _ hq hF hR).eqTrans
    (Prf.eqTrans ?_ (coeff_mul_assoc q F R S _ _ _ hq hF hR).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    (coeff_mul_comm q F R S _ A (le_trans Common.one_le_two hq) hF)

theorem pair_second (q F R S A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (powerPair q F R S A B i j) B ≐ powerPair q F R S A B i (succ j) := by
  unfold powerPair
  ipra_rw [coeff_power_succ] using [subst_coeffMul]
  exact coeff_mul_assoc q F R S _ _ _ hq hF hR

theorem pair_initial (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (powerPair q F R S A B zero zero) ≐ coeffUnit q F R S := by
  refine (one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  exact (mul_pair_congr q F R S (coeff_power_zero _ _ _ _ _) (coeff_power_zero _ _ _ _ _)).eqTrans
    (unit_square q F R S hq hF hR)

#print axioms subst_powerPair
#print axioms pair_first
#print axioms pair_second
#print axioms pair_initial

/-- The term with exponent i of A in the expansion of (A+B)^m. -/
def cell (q F R S A B m i : PTm n) :=
  coeffScale q F (binom m i) (powerPair q F R S A B i (monus m i))
omit [Coefficients] in
ipra_subst cell [subst_coeffScale,subst_powerPair,binom,bden,Analysis.Products.fact]

private theorem cell_scale_congr (q F : PTm n) {a b A B : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ b) (hA : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b B := by
  ipra_rw [ha,hA] using [subst_coeffScale]

private theorem pair_shift (q F R S A B i : PTm n) {j k : PTm n} (h : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] powerPair q F R S A B i j ≐ powerPair q F R S A B i k := by
  ipra_rw [h] using [subst_powerPair]

theorem pascal (q F R S A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i m) :
    let c := cell q F R S A B
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] c (succ m) (succ i) ≐ coeffAdd q F (mul (c m i) A) (mul (c m (succ i)) B) := by
  have pos := le_trans Common.one_le_two hq
  intro c mul
  let P := powerPair q F R S A B
  let T := P (succ i) (monus m i)
  have left : Γ ⊢[PRAAx] mul (c m i) A ≐ coeffScale q F (binom m i) T :=
    (coeff_scalar_left q F R S _ _ _ pos).eqTrans
      (cell_scale_congr q F (.eqRefl _) (pair_first q F R S A B _ _ hq hF hR))
  have right : Γ ⊢[PRAAx] mul (c m (succ i)) B ≐ coeffScale q F (binom m (succ i)) T :=
    (coeff_scalar_left q F R S _ _ _ pos).eqTrans
      (cell_scale_congr q F (.eqRefl _) ((pair_second q F R S A B _ _ hq hF hR).eqTrans
        (pair_shift q F R S A B _ (Common.monus_succ_of_lt hi).eqSymm)))
  exact (cell_scale_congr q F (pascal_at hi) (pair_shift q F R S A B _ (succ_monus_succ m i))).eqTrans
    ((scalar_add_vec _ _ _ _ T pos).eqTrans (sum_congr _ _ left right).eqSymm)

theorem pascal_first (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := cell q F R S A B
    Γ ⊢[PRAAx] c (succ m) zero ≐ coeffMul q F R S (c m zero) B := by
  intro c
  have k := (binom_zero' (Γ := Γ) (succ m)).eqTrans (binom_zero' m).eqSymm
  have e := (monus_zero (Γ := Γ) (succ m)).eqTrans (congrSucc (monus_zero m).eqSymm)
  refine (cell_scale_congr q F k (pair_shift q F R S A B zero e)).eqTrans ?_
  exact ((coeff_scalar_left q F R S _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (cell_scale_congr q F (.eqRefl _) (pair_second q F R S A B _ _ hq hF hR))).eqSymm

theorem pascal_last (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := cell q F R S A B
    Γ ⊢[PRAAx] c (succ m) (succ m) ≐ coeffMul q F R S (c m m) A := by
  intro c
  have k := (binom_self' (Γ := Γ) (succ m)).eqTrans (binom_self' m).eqSymm
  refine (cell_scale_congr q F k (pair_shift q F R S A B (succ m) (succ_monus_succ m m))).eqTrans ?_
  exact ((coeff_scalar_left q F R S _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (cell_scale_congr q F (.eqRefl _) (pair_first q F R S A B _ _ hq hF hR))).eqSymm

#print axioms subst_cell
#print axioms pascal
#print axioms pascal_first
#print axioms pascal_last

def rowData (q F R S A B m : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT A B) m)
omit [Coefficients] in
ipra_subst rowData

def rowBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  cell (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (sndT (sndT (var 1))) (var 0)

theorem row_body_at (q F R S A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody i (rowData q F R S A B m) ≐ cell q F R S A B m i := by
  ipra_eval [rowBody,rowData,subst_cell]

/-- Sum the first N entries of the m-th row. -/
def row (q F R S A B m N : PTm n) :=
  coeffSum rowBody q F N (rowData q F R S A B m)
omit [Coefficients] in
ipra_subst row [subst_coeffSum,subst_rowData]

theorem row_succ (q F R S A B m N : PTm n) :
    Γ ⊢[PRAAx] row q F R S A B m (succ N) ≐
      coeffAdd q F (row q F R S A B m N) (cell q F R S A B m N) :=
  (coeff_sum_succ _ _ _ _ _).eqTrans
    (sum_congr _ _ (.eqRefl _) (row_body_at _ _ _ _ _ _ _ _))

theorem row_one (q F R S A B m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] row q F R S A B m one ≐ cell q F R S A B m zero :=
  (row_succ q F R S A B m zero).eqTrans
    ((sum_congr _ _ (coeff_sum_zero _ _ _ _) (.eqRefl _)).eqTrans
      (zero_scalar _ _ _ _ hq))

#print axioms subst_rowData
#print axioms row_body_at
#print axioms subst_row
#print axioms row_succ
#print axioms row_one

private theorem rotate (q F a b c d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let add := coeffAdd q F
    Γ ⊢[PRAAx] add (add a b) (add c d) ≐ add (add a (add b d)) c := by
  refine (sum_congr _ _ (.eqRefl _) (add_comm_vec q F c d)).eqTrans ?_
  exact (add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans
    (sum_congr _ _ (add_assoc_vec _ _ _ _ _ hq) (.eqRefl _))

/-- At a partial row the next multiplication leaves exactly one
unpaired term, the contribution of A from the last cell. -/
theorem partial_row (q F R S A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coeffMul q F R S (row q F R S A B m (succ i)) (coeffAdd q F A B) ≐
      coeffAdd q F (row q F R S A B (succ m) (succ i))
        (coeffMul q F R S (cell q F R S A B m i) A) := by
  ipra_induct_upto i using [subst_coeffMul,subst_coeffAdd,subst_row,subst_cell]
  · have pos := le_trans Common.one_le_two hq
    refine (mul_pair_congr q F R S (row_one _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
    refine (mul_add_vec q F R S _ _ _ pos).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
    exact sum_congr _ _ ((pascal_first q F R S A B m hq hF hR).eqSymm.eqTrans
      (row_one _ _ _ _ _ _ _ pos).eqSymm) (.eqRefl _)
  · ipra_step [ih,hj] with [hq,hF,hR,hi] using [subst_coeffMul,subst_coeffAdd,subst_row,subst_cell]
    ipra_scope j sh Δ shifting [q,F,R,S,A,B,m]
    have pos := le_trans Common.one_le_two hq
    have e := pascal q' F' R' S' A' B' m' j hq hF hR (lt_of_lt_of_le hj hi)
    refine (mul_pair_congr q' F' R' S' (row_succ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (add_mul_vec q' F' R' S' _ _ _ pos).eqTrans ?_
    refine (sum_congr _ _ ih (mul_add_vec q' F' R' S' _ _ _ pos)).eqTrans ?_
    refine (rotate _ _ _ _ _ _ pos).eqTrans ?_
    exact sum_congr _ _ ((sum_congr _ _ (.eqRefl _) e.eqSymm).eqTrans
      (row_succ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _)

#print axioms partial_row

theorem next_row (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (row q F R S A B m (succ m)) (coeffAdd q F A B) ≐
      row q F R S A B (succ m) (succ (succ m)) := by
  refine (partial_row q F R S A B m m hq hF hR (le_refl _)).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) (pascal_last q F R S A B m hq hF hR).eqSymm).eqTrans
    (row_succ _ _ _ _ _ _ _ _).eqSymm

/-- Expand a power of a sum using the full row of m+1 terms. -/
theorem binomial (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F A B) m ≐ row q F R S A B m (succ m) := by
  ipra_induct m using [subst_coeffPower,subst_coeffAdd,subst_row]
  · refine (coeff_power_zero _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
    refine (row_one _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
    unfold cell
    ipra_rw [binom_zero',monus_zero] using [subst_coeffScale,subst_powerPair]
    exact pair_initial _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF,hR] using [subst_coeffPower,subst_coeffAdd,subst_row]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans (next_row _ _ _ _ _ _ _ hq hF hR)

#print axioms next_row
#print axioms binomial

end LeanProofs.IPRA.Algebra.FiniteSeries
