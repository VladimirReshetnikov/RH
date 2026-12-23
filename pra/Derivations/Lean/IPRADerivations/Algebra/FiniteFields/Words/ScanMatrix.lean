import IPRADerivations.Algebra.FiniteFields.Words.ScanPrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedAction

/-! # A rectangular matrix for polynomial evaluation

Column j stores the d prime-field digits of b x^j. Multiplication
by a single column of L coefficients reads b times the Horner scan.
Neither L nor the evaluation point is tied to the field degree. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x b L i j k : PTm n}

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

theorem scan_matrix_lt (x b L : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] lt (scanMatrix p d H x b L) (PackedRectangle.size p d L) :=
  code_lt _ _ _ (pw_one_le (pos h) d)

theorem scan_matrix_column (x b : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] PackedRectangle.column p d (scanMatrix p d H x b L) j ≐
      mul p d H b (power p d H x j) := by
  have live := pw_one_le (pos h) d
  exact (code_digit scanColumn (pairT b (args p d H x)) live hj).eqTrans
    ((congrAp2 remF (scan_column p d H x b j) (.eqRefl _)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le live) (bound h _ _)).andE₂)

theorem scan_matrix_entry (x b : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry p d (scanMatrix p d H x b L) i j ≐
      coef p (mul p d H b (power p d H x j)) i :=
  (entry_digit _ _ (pos h) hi).eqTrans
    (coef_congr (.eqRefl _) (scan_matrix_column x b h hj) (.eqRefl _))

private def scanDot (p d H x b L A i k : PTm n) :=
  ap2 (sumF factor) k (pairT (pairT i zero)
    (PackedRectangle.args p d L (scanMatrix p d H x b L) A))

ipra_subst scanDot [PackedRectangle.subst_args,subst_scanMatrix]

private theorem scan_dot_succ (x b A : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] scanDot p d H x b L A i (succ k) ≐
      scanDot p d H x b L A i k + coef p A k * coef p (mul p d H b (power p d H x k)) i :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ((factor_at _ _ _ _ _ _ _ _).eqTrans
    ((congrMul (scan_matrix_entry x b h hi hk) (vector_entry p L A k)).eqTrans (mul_comm _ _))))

private theorem scan_dot_prefix (A : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] le k L) :
    Γ ⊢[PRAAx] rem (scanDot p d H x b L A i k) p ≐
      coef p (mul p d H b (scan p d H x A k k)) i := by
  ipra_induct_upto k using [subst_scanDot,subst_coef,subst_mul,subst_scan]
  · unfold scanDot
    ipra_rw [sum_zero,rem_zero,start,right_zero h,coef_zero_word (pos h)] using [subst_coef,subst_mul]
  · ipra_step [ih,hs] with [h,hx,hb,hi,hk] using
      [subst_scanDot,subst_coef,subst_mul,subst_scan,subst_valid]
    refine (congrAp2 remF (scan_dot_succ _ _ _ h hi (le_trans hs hk)) (.eqRefl _)).eqTrans ?_
    exact (rem_add_rems _ _ (Common.pos_of_one_le (pos h))).eqTrans
      ((congrAp2 remF (congrAdd ih (.eqRefl _)) (.eqRefl _)).eqTrans
        (weighted_scan_digit h hx hb hi _ _).eqSymm)

theorem scan_matrix_digit (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (L A : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] coef p (PackedRectangle.mul p d L one (scanMatrix p d H x b L) A) i ≐
      coef p (mul p d H b (scan p d H x A L L)) i :=
  (vector_entry _ _ _ _).eqSymm.eqTrans ((mul_at _ _ _ (pos h) hi (le_refl one)).eqTrans
    (scan_dot_prefix A h hx hb hi (le_refl L)))

theorem scan_matrix_action (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) (L A : PTm n) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d L one (scanMatrix p d H x b L) A ≐
      mul p d H b (scan p d H x A L L) := by
  have eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      coef (Syn.shift p) (Syn.shift (PackedRectangle.mul p d L one (scanMatrix p d H x b L) A))
        (var 0) ≐ coef (Syn.shift p) (Syn.shift (mul p d H b (scan p d H x A L L))) (var 0)) := by
    ipra_enter [hi] with [h,hx,hb] using
      [subst_coef,PackedRectangle.subst_mul,subst_scanMatrix,subst_mul,subst_scan,subst_valid]
    exact scan_matrix_digit h hx hb _ _ hi
  exact word_ext (pos h) (lt_congr (.eqRefl _) (Common.pw_one _)
    (PackedRectangle.mul_lt _ _ _ _ _ (pos h))) (bound h _ _) (eq.allOpen.wk.impE .hyp0)

#print axioms scan_matrix_lt
#print axioms scan_matrix_column
#print axioms scan_matrix_entry
#print axioms scan_matrix_digit
#print axioms scan_matrix_action

end LeanProofs.IPRA.Algebra.FiniteFields
