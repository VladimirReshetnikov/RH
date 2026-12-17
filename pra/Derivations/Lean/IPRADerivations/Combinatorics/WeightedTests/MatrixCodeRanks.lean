import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeEnumeration

/-! # A permutation of the retained ranks in each direction

Use one index for both factors. The action on their simultaneous code
provides both inverse laws, with no count of the group order needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j g h : PTm n}

def move (rev : Bool) (q p d f g h : PTm n) :=
  index q p d f (translate rev q p d f (code q p d f g) (code q p d f h))
ipra_subst move [subst_index,subst_translate,subst_code]

theorem move_lt (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    Γ ⊢[PRAAx] lt (move rev q p d f g h) (total q p d f) :=
  index_lt hq hp (translate_valid rev hq hp (code_valid hg) (code_valid hh))

theorem code_move (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    Γ ⊢[PRAAx] code q p d f (move rev q p d f g h) ≐
      translate rev q p d f (code q p d f g) (code q p d f h) :=
  code_index hq hp (translate_valid rev hq hp (code_valid hg) (code_valid hh))

theorem undo_move (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    Γ ⊢[PRAAx] move (!rev) q p d f g (move rev q p d f g h) ≐ h := by
  have e := (code_move (!rev) hq hp hg (move_lt rev hq hp hg hh))
  ipra_rw [code_move rev hq hp hg hh] at e using [subst_translate]
  have eq := e.eqTrans (undo rev hq hp (code_valid hg) (code_valid hh))
  refine (index_code (move_lt (!rev) hq hp hg (move_lt rev hq hp hg hh))).eqSymm.eqTrans ?_
  ipra_rw [eq] using [subst_index]
  exact index_code hh

def lookup : PTm 2 :=
  let w := var 1
  code (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT (sndT w)) (var 0)

def permutation (rev : Bool) : PTm 2 :=
  let w := sndT (var 1)
  move rev (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT (sndT w)) (fstT (var 1)) (var 0)

theorem lookup_at (q p d f g : PTm n) :
    Γ ⊢[PRAAx] inst2 lookup g (args q p d f) ≐ code q p d f g := by
  ipra_eval [lookup,args,subst_code]

theorem permutation_at (rev : Bool) (q p d f g h : PTm n) :
    Γ ⊢[PRAAx] inst2 (permutation rev) h (pairT g (args q p d f)) ≐ move rev q p d f g h := by
  ipra_eval [permutation,args,subst_move]

theorem lookup_zero (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] inst2 lookup zero (args q p d f) ≐ origin q p d f :=
  (lookup_at _ _ _ _ _).eqTrans (code_zero d f hq hp)

theorem lookup_relative (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 lookup (inst2 (permutation true) h (pairT g u)) u ≐
      translate true q p d f (code q p d f g) (code q p d f h) :=
  (congrInst2 lookup (permutation_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((lookup_at _ _ _ _ _).eqTrans (code_move true hq hp hg hh))

#print axioms move_lt
#print axioms undo_move
#print axioms lookup_relative

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
