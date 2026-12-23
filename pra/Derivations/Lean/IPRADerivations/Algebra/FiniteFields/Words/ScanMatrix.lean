import IPRADerivations.Algebra.FiniteFields.Words.ScanPrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedAction

/-! # A rectangular matrix for polynomial evaluation

Column j stores the d base-p digits of b x^j. Multiplication
by a single column of L coefficients reads b times the Horner scan.
Neither L nor the evaluation point is tied to the degree of the quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.OrbitRead (scan subst_scan start)
open LeanProofs.IPRA.Foundations.ResidueWords (code subst_code code_lt code_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open PackedRectangle (entry entry_digit factor factor_at mul_at)
open ColumnFrames (vector_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x b L i j k q J : PTm n}

private def scanColumn : PTm 2 :=
  let v := sndT (var 1)
  let p := fstT v
  let d := fstT (sndT v)
  let H := fstT (sndT (sndT v))
  let x := sndT (sndT (sndT v))
  mul p d H (fstT (var 1)) (power p d H x (var 0))

def scanMatrix (p d H x b L : PTm n) :=
  code scanColumn L (pairT b (args p d H x)) (pw p d)

ipra_subst scanMatrix [subst_code,subst_args]

private theorem scan_column (p d H x b j : PTm n) :
    Γ ⊢[PRAAx] inst2 scanColumn j (pairT b (args p d H x)) ≐ mul p d H b (power p d H x j) := by
  unfold args
  ipra_eval [scanColumn,subst_mul,subst_power]

theorem scan_matrix_lt_of_pos (d J X B L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (scanMatrix q d J X B L) (PackedRectangle.size q d L) :=
  code_lt _ _ _ (pw_one_le hq d)

theorem scan_matrix_column_of_bounds (X B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] PackedRectangle.column q d (scanMatrix q d J X B L) j ≐
      mul q d J B (power q d J X j) := by
  have live := pw_one_le (le_trans Common.one_le_two hq) d
  exact (code_digit scanColumn (pairT B (args q d J X)) live hj).eqTrans
    ((rem_of_eq (scan_column q d J X B j)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le live) (monic_mul_lt _ _ hq hJ)).andE₂)

theorem scan_matrix_entry_of_bounds (X B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry q d (scanMatrix q d J X B L) i j ≐
      coef q (mul q d J B (power q d J X j)) i :=
  (entry_digit _ _ (le_trans Common.one_le_two hq) hi).eqTrans
    (coef_congr (.eqRefl _) (scan_matrix_column_of_bounds X B hq hJ hj) (.eqRefl _))

private def scanDot (p d H x b L A i k : PTm n) :=
  ap2 (sumF factor) k (pairT (pairT i zero)
    (PackedRectangle.args p d L (scanMatrix p d H x b L) A))

ipra_subst scanDot [PackedRectangle.subst_args,subst_scanMatrix]

private theorem scan_dot_succ (x b A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] scanDot p d H x b L A i (succ k) ≐
      scanDot p d H x b L A i k + coef p A k * coef p (mul p d H b (power p d H x k)) i :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ((factor_at _ _ _ _ _ _ _ _).eqTrans
    ((congrMul (scan_matrix_entry_of_bounds x b hp hH hi hk) (vector_entry p L A k)).eqTrans (mul_comm _ _))))

private theorem scan_dot_prefix (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] le k L) :
    Γ ⊢[PRAAx] rem (scanDot p d H x b L A i k) p ≐
      coef p (mul p d H b (scan p d H x A k k)) i := by
  have l := le_trans Common.one_le_two hp
  ipra_induct_upto k using [subst_scanDot,subst_coef,subst_mul,subst_scan]
  · unfold scanDot
    ipra_rw [sum_zero,rem_zero,start,monic_right_zero hp hH,coef_zero_word l] using [subst_coef,subst_mul]
  · ipra_step [ih,hs] with [hp,hd,hH,hx,hb,hi,hk,l] using
      [subst_scanDot,subst_coef,subst_mul,subst_scan]
    refine (congrAp2 remF (scan_dot_succ _ _ _ hp hH hi (le_trans hs hk)) (.eqRefl _)).eqTrans ?_
    exact (rem_add_rems _ _ (Common.pos_of_one_le l)).eqTrans
      ((congrAp2 remF (congrAdd ih (.eqRefl _)) (.eqRefl _)).eqTrans
        (weighted_scan_digit_of_bounds hp hd hH hx hb hi _ _).eqSymm)

theorem scan_matrix_digit_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (L A : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] coef p (PackedRectangle.mul p d L one (scanMatrix p d H x b L) A) i ≐
      coef p (mul p d H b (scan p d H x A L L)) i :=
  (vector_entry _ _ _ _).eqSymm.eqTrans ((mul_at _ _ _ (le_trans Common.one_le_two hp) hi (le_refl one)).eqTrans
    (scan_dot_prefix A hp hd hH hx hb hi (le_refl L)))

theorem scan_matrix_action_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) (L A : PTm n) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d L one (scanMatrix p d H x b L) A ≐
      mul p d H b (scan p d H x A L L) := by
  have l := le_trans Common.one_le_two hp
  have eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      coef (Syn.shift p) (Syn.shift (PackedRectangle.mul p d L one (scanMatrix p d H x b L) A))
        (var 0) ≐ coef (Syn.shift p) (Syn.shift (mul p d H b (scan p d H x A L L))) (var 0)) := by
    ipra_enter [hi] with [hp,hd,hH,hx,hb] using
      [subst_coef,PackedRectangle.subst_mul,subst_scanMatrix,subst_mul,subst_scan]
    exact scan_matrix_digit_of_bounds hp hd hH hx hb _ _ hi
  exact word_ext l (lt_congr (.eqRefl _) (Common.pw_one _)
    (PackedRectangle.mul_lt _ _ _ _ _ l)) (monic_mul_lt _ _ hp hH) (eq.allOpen.wk.impE .hyp0)

theorem scan_matrix_lt (x b L : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] lt (scanMatrix p d H x b L) (PackedRectangle.size p d L) :=
  scan_matrix_lt_of_pos d H x b L (pos h)

theorem scan_matrix_column (x b : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] PackedRectangle.column p d (scanMatrix p d H x b L) j ≐
      mul p d H b (power p d H x j) :=
  scan_matrix_column_of_bounds x b (base h) h.andE₂.andE₂.andE₁ hj

theorem scan_matrix_entry (x b : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry p d (scanMatrix p d H x b L) i j ≐
      coef p (mul p d H b (power p d H x j)) i :=
  scan_matrix_entry_of_bounds x b (base h) h.andE₂.andE₂.andE₁ hi hj

theorem scan_matrix_digit (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (L A : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] coef p (PackedRectangle.mul p d L one (scanMatrix p d H x b L) A) i ≐
      coef p (mul p d H b (scan p d H x A L L)) i :=
  scan_matrix_digit_of_bounds (base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁ hx hb L A hi

theorem scan_matrix_action (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) (L A : PTm n) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d L one (scanMatrix p d H x b L) A ≐
      mul p d H b (scan p d H x A L L) :=
  scan_matrix_action_of_bounds (base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁ hx hb L A

#print axioms scan_matrix_lt_of_pos
#print axioms scan_matrix_column_of_bounds
#print axioms scan_matrix_entry_of_bounds
#print axioms scan_matrix_digit_of_bounds
#print axioms scan_matrix_action_of_bounds
#print axioms scan_matrix_lt
#print axioms scan_matrix_column
#print axioms scan_matrix_entry
#print axioms scan_matrix_digit
#print axioms scan_matrix_action

end LeanProofs.IPRA.Algebra.FiniteFields
