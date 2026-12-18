import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCardinality

/-! # Multiplication and relative position in a single tuple factor

Both index permutations act on the retained ranks, including the
empty tuple. Their definitions use multiplication of the underlying
codes followed by ranking at this modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d f g h : PTm n}

def move (rev : Bool) (q d f g h : PTm n) :=
  index q d f (translate rev q d f (code q d f g) (code q d f h))

ipra_subst move [subst_index,subst_translate,subst_code]

theorem move_lt (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hh : Γ ⊢[PRAAx] lt h (total q d f)) :
    Γ ⊢[PRAAx] lt (move rev q d f g h) (total q d f) :=
  index_lt hq (translate_valid rev hq (code_valid hg) (code_valid hh))

theorem code_move (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hh : Γ ⊢[PRAAx] lt h (total q d f)) :
    Γ ⊢[PRAAx] code q d f (move rev q d f g h) ≐
      translate rev q d f (code q d f g) (code q d f h) :=
  code_index hq (translate_valid rev hq (code_valid hg) (code_valid hh))

theorem undo_move (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hh : Γ ⊢[PRAAx] lt h (total q d f)) :
    Γ ⊢[PRAAx] move (!rev) q d f g (move rev q d f g h) ≐ h := by
  change Γ ⊢[PRAAx] index q d f (translate (!rev) q d f (code q d f g)
    (code q d f (move rev q d f g h))) ≐ h
  ipra_rw [code_move rev hq hg hh,undo rev hq (code_valid hg) (code_valid hh)]
    using [subst_translate,subst_index]
  exact index_code hh

def permutation (rev : Bool) : PTm 2 :=
  let w := sndT (var 1)
  move rev (fstT w) (fstT (sndT w)) (sndT (sndT w)) (fstT (var 1)) (var 0)

theorem permutation_at (rev : Bool) (q d f g h : PTm n) :
    Γ ⊢[PRAAx] inst2 (permutation rev) h (pairT g (args q d f)) ≐ move rev q d f g h := by
  ipra_eval [permutation,args,subst_move]

theorem translation_embeds (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) :
    Γ ⊢[PRAAx] embeds (permutation rev) (permutation (!rev)) (total q d f) (total q d f)
      (pairT g (args q d f)) := by
  unfold embeds
  ipra_enter [hh] with [hq,hg] using [subst_total,subst_args,subst_inst2]
  ipra_rw [permutation_at rev,permutation_at (!rev)] using [subst_inst2]
  exact .andI (move_lt rev hq hg hh) (undo_move rev hq hg hh)

theorem permutes_ranks (hq : Γ ⊢[PRAAx] le two q) (hg : Γ ⊢[PRAAx] lt g (total q d f)) :
    Γ ⊢[PRAAx] permutes (permutation false) (permutation true) (total q d f)
      (pairT g (args q d f)) :=
  of_embeddings (translation_embeds false hq hg) (translation_embeds true hq hg)

#print axioms code_move
#print axioms permutes_ranks

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
