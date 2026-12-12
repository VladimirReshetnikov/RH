import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadColumnPairing
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-! Conjugating the character by any permutation that fixes the
coefficient function leaves the full principal pairing unchanged.
The permutation can read both inputs as well as the conjugating index. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (row row_entry)
open GaussianRationalPermutationSum (mappedBody inst2_mappedBody contract subst_contract permutation_sum)
open SpreadGramError (inner mixedTerm mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fixed (X p : PTm 2) (N g x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    inst2 X (inst2 p (var 0) (pairT (Syn.shift g) (pairT (Syn.shift x) (Syn.shift y)))) (Syn.shift x) ≐
      inst2 X (var 0) (Syn.shift x))

ipra_subst fixed [Syn.subst_shift,Syn.shift_subst]

def orbit (Y p : PTm 2) : PTm 3 :=
  inst2 Y (inst2 p (var 1) (pairT (var 0) (var 2))) (sndT (var 2))

def term (X Y p : PTm 2) : PTm 3 :=
  qmul (point (inst2 X (var 1) (fstT (var 2)))) (orbit Y p)

def liftBody (t : PTm 2) : PTm 2 := inst2 t (var 0) (sndT (var 1))

theorem lift_at (t : PTm 2) (i g u : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftBody t) i (pairT g u) ≐ inst2 t i u := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g u] (liftBody t) ≐ _
  simp only [liftBody,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 t (.eqRefl _) (snd_pair _ _)

theorem orbit_at (Y p : PTm 2) (g i x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (orbit Y p) g i (pairT x y) ≐
      inst2 Y (inst2 p i (pairT g (pairT x y))) y := by
  simp only [orbit,inst3,subst_inst2,subst_pairT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrInst2 Y (.eqRefl _) (snd_pair _ _)

theorem term_at (X Y p : PTm 2) (g i x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (term X Y p) g i (pairT x y) ≐
      qmul (point (inst2 X i x)) (inst3 (orbit Y p) g i (pairT x y)) := by
  simp only [term,inst3,subst_qmul,subst_point,subst_inst2,subst_fstT,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_two]
  exact qmul_congr (point_congr (congrInst2 X (.eqRefl _) (fst_pair _ _))) (.eqRefl _)

theorem fixed_at (X p : PTm 2) (N g x y i : PTm n)
    (h : Γ ⊢[PRAAx] fixed X p N g x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 X (inst2 p i (pairT g (pairT x y))) x ≐ inst2 X i x := by
  ipra_elim h at i with [hi] using [fixed]

theorem invariant (X Y p q : PTm 2) (N g x y : PTm n)
    (perm : Γ ⊢[PRAAx] contract p q N (pairT g (pairT x y)))
    (h : Γ ⊢[PRAAx] fixed X p N g x y) :
    Γ ⊢[PRAAx] row (term X Y p) g N (pairT x y) ≐ inner X Y N x y := by
  unfold contract at perm
  ipra_rcases perm as ⟨hp,hq,left,right⟩
  have e := permutation_sum (liftBody (mixedTerm X Y)) p q N _ hp hq left right
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (e.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_))
  · ipra_enter [hi] with [h] using [subst_fixed]
    ipra_scope i sh Δ shifting [N,x,y,g]
    have f := fixed_at X p N' g' x' y' i h hi
    rw [← GaussianRationalFubini.row_body_at]
    refine (row_entry (Γ := Δ) (term X Y p) g' i (pairT x' y')).eqTrans ((term_at X Y p g' i x' y').eqTrans ?_)
    exact (qmul_congr (point_congr f.eqSymm) (orbit_at Y p _ _ _ _)).eqTrans
      ((lift_at _ _ _ _).eqTrans (mixed_at X Y _ _ _)).eqSymm
  · ipra_enter [hi]
    exact lift_at _ _ _ _

#print axioms invariant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
