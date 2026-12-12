import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueRational

/-! Replace both rectangular stacks by congruent entries. Apply the
same reduction to the running dot product after each additional row. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalCrossPolynomial (dot dot_zero dot_succ subst_dot)
open TerminalCrossGram (gram lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def line (F m A B d k i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift k) ⟶
  image (Syn.shift F) (Syn.shift m) (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift d) ≐
  image (Syn.shift F) (Syn.shift m) (cell (Syn.shift B) (Syn.shift i) (var 0)) (Syn.shift d))

def entries (F m A B d h k : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift h) ⟶
  line (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift B) (Syn.shift d) (Syn.shift k) (var 0))

ipra_subst line [Syn.subst_shift,Syn.shift_subst,subst_image,subst_cell]
ipra_subst entries [Syn.subst_shift,Syn.shift_subst,subst_line]

theorem read {F m A B d h k i j : PTm n} (e : Γ ⊢[PRAAx] entries F m A B d h k)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] image F m (cell A i j) d ≐ image F m (cell B i j) d := by
  ipra_specialize e at i as r with [hi] using [entries,subst_line]
  ipra_elim r at j with [hj] using [line,subst_image,subst_cell]

theorem dots (F m P Q A B d h k i j t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] entries F m P A d h k) (y : Γ ⊢[PRAAx] entries F m Q B d h k)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (ht : Γ ⊢[PRAAx] le t h) :
    Γ ⊢[PRAAx] image F m (dot P Q d i j t) (d+d) ≐ image F m (dot A B d i j t) (d+d) := by
  ipra_induct_upto t using [subst_dot,subst_image]
  · exact image_congr ((dot_zero _ _ _ _ _).eqTrans (dot_zero _ _ _ _ _).eqSymm)
  · ipra_step [ih,hr] with [hm,x,y,hi,hj,ht] using [subst_entries,subst_dot,subst_image]
    have u := le_trans hr ht
    have b := image_mul hm (read x u hi) (read y u hj)
    exact (image_congr (dot_succ _ _ _ _ _ _)).eqTrans ((image_add hm ih b).eqTrans
      (image_congr (dot_succ _ _ _ _ _ _)).eqSymm)

theorem gram_entry (F m P Q A B d h k i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] entries F m P A d h k) (y : Γ ⊢[PRAAx] entries F m Q B d h k)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] image F m (cell (gram P Q d h k) i j) (d+d) ≐
      image F m (cell (gram A B d h k) i j) (d+d) :=
  (image_congr (lookup _ _ _ _ _ _ _ hi hj)).eqTrans
    ((dots _ _ _ _ _ _ _ _ _ _ _ _ hm x y hi hj (le_refl h)).eqTrans
      (image_congr (lookup _ _ _ _ _ _ _ hi hj)).eqSymm)

#print axioms dots
#print axioms gram_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
