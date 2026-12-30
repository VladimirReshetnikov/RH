import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedBoxPoints

/-! # Signs computed from pairs of supported words

The pairing takes two codes (radius, word) and the fixed parameter.
The selected binary word acts by the same character at every radius.
Only the row argument of this character refers to the finite table. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedBoxPairing

open_ipra

open LeanProofs.IPRA.Combinatorics.SignedBoxShell (size)
open GaussianSignedBoxPoints (point code position param point_at param_at subst_point subst_param)
open GaussianSignedBoxSeries (base len)
open GaussianSignedShell (choice weight weight_at)
open GaussianBinaryAverage (phase phase_at subst_phase character character_factor factor)
open GaussianRationalTupleExpansion (choiceBody choiceData subst_choiceData)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def table (E Q : PTm 3) : PTm 3 :=
  inst3 Q (point E (var 0) (var 2)) (point E (var 1) (var 2)) (param (var 2))

def against (E Q : PTm 3) : PTm 3 :=
  inst3 Q (point E (var 0) (var 2)) (var 1) (param (var 2))

def sign (E Q : PTm 3) (w v x : PTm n) :=
  qmul (phase (inst3 Q v v (param x)))
    (character (phase (against E Q)) (GaussianSignedShell.size (len E) x) w v x)

theorem table_at (E Q : PTm 3) (i j x : PTm n) :
    inst3 (table E Q) i j x = inst3 Q (point E i x) (point E j x) (param x) := by
  change Syn.subst ![i,j,x] (table E Q) = _
  simp only [table,subst_inst3,subst_point,subst_param,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

theorem against_at (E Q : PTm 3) (i v x : PTm n) :
    inst3 (against E Q) i v x = inst3 Q (point E i x) v (param x) := by
  change Syn.subst ![i,v,x] (against E Q) = _
  simp only [against,subst_inst3,subst_point,subst_param,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

theorem pairing_at (E Q : PTm 3) (H K p B r s i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (size E H r p)) (hj : Γ ⊢[PRAAx] lt j (size E H s p)) :
    let x := base H K p B
    Γ ⊢[PRAAx] inst3 (table E Q) (position E r i x) (position E s j x) x ≐
      inst3 Q (code E H r p i) (code E H s p j) p := by
  dsimp only
  rw [table_at]
  exact congrInst3 Q (point_at E H K p B r i hi) (point_at E H K p B s j hj) (param_at H K p B)

theorem character_at (E Q : PTm 3) (M w j x : PTm n) :
    Γ ⊢[PRAAx] character (phase (table E Q)) M w j x ≐
      character (phase (against E Q)) M w (point E j x) x := by
  apply GaussianRationalFiniteProduct.product_congr_bounded
    (choiceBody (factor (phase (table E Q)))) (choiceBody (factor (phase (against E Q)))) M
    (choiceData two w (pairT j x)) (choiceData two w (pairT (point E j x) x))
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hi] using [subst_choiceData,subst_point,subst_pairT,subst_inst2,two]
  ipra_scope i sh Δ shifting [w,j,x]
  have a := character_factor (Γ := Δ) (phase (table E Q)) w' i j' x'
  have b := character_factor (Γ := Δ) (phase (against E Q)) w' i (point E j' x') x'
  rw [phase_at,table_at] at a
  rw [phase_at,against_at] at b
  simpa only [GaussianRationalTupleExpansion.choice_entry] using! a.eqTrans b.eqSymm

theorem weight_on_word (E Q : PTm 3) (A : PTm 2) (f : PR 2) (t : PTm 2)
    (H K p B r j : PTm n) (hj : Γ ⊢[PRAAx] lt j (size E H r p)) :
    let x := base H K p B
    let w := choice (table E Q) (len E) A f t x
    Γ ⊢[PRAAx] inst2 (weight (table E Q) (len E) A f t) j (pairT r x) ≐
      sign E Q w (code E H r p j) x := by
  let x := base H K p B
  let i := position E r j x
  let w := choice (table E Q) (len E) A f t x
  refine (weight_at (table E Q) (len E) A f t r j x).eqTrans ?_
  refine (qmul_congr (.eqRefl (inst3 (phase (table E Q)) i i x))
    (character_at E Q (GaussianSignedShell.size (len E) x) w i x)).eqTrans ?_
  rw [phase_at,table_at]
  have e : Γ ⊢[PRAAx] point E i x ≐ code E H r p j := point_at E H K p B r j hj
  unfold sign
  ipra_rw [e] using [GaussianRationalHorner.subst_qmul,subst_phase,subst_inst3,
    GaussianBinaryAverage.subst_character]

#print axioms table_at
#print axioms against_at
#print axioms pairing_at
#print axioms character_at
#print axioms weight_on_word

end LeanProofs.IPRA.Analysis.GaussianSignedBoxPairing
