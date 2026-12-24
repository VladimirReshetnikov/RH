import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.Pigeonhole
import IPRADerivations.Foundations.KeyDescent

/-! # The number of keys bounds the length of descent

The key of the zero index is unrestricted. For pigeonhole, label the
stationary tail with the key of index one. If the orbit is still positive
at time S, this convention preserves all its first S+1 labels. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.KeyDescent

open_ipra
open RangeMaximum (maxT subst_maxT le_maxT_l maxT_le maxT_eq_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {I S x i t : PTm n}

def keyBound (f : PTm 2) (I S x : PTm n) :=
  Fm.all (le one (var 0) ⟶ le (var 0) (Syn.shift I) ⟶
    lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift S))

ipra_subst keyBound [subst_inst2]

theorem key_lt (bound : Γ ⊢[PRAAx] keyBound f I S x) (pos : Γ ⊢[PRAAx] le one i)
    (hi : Γ ⊢[PRAAx] le i I) : Γ ⊢[PRAAx] lt (inst2 f i x) S := by
  ipra_elim bound at i with [pos,hi] using [keyBound,subst_inst2]

private def visit (f : PTm 2) : PTm 2 :=
  inst2 f (maxT one (index f (var 0) (fstT (var 1)) (sndT (var 1)))) (sndT (var 1))

private theorem visit_at (f : PTm 2) (t I x : PTm n) :
    Γ ⊢[PRAAx] inst2 (visit f) t (pairT I x) ≐ inst2 f (maxT one (index f t I x)) x := by
  ipra_eval! [visit,subst_inst2,subst_maxT,subst_index]

private theorem visit_live (h : Γ ⊢[PRAAx] le one (index f t I x)) :
    Γ ⊢[PRAAx] inst2 (visit f) t (pairT I x) ≐ inst2 f (index f t I x) x :=
  (visit_at f t I x).eqTrans (congrInst2 f (maxT_eq_right h) (.eqRefl x))

private theorem visit_range (bound : Γ ⊢[PRAAx] keyBound f I S x)
    (start : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] Permutation.rangeAll (visit f) S (pairT I x) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [bound,start] using [subst_keyBound,subst_pairT]
  exact lt_congr (visit_at f _ _ _).eqSymm (.eqRefl _)
    (key_lt bound (le_maxT_l _ _) (maxT_le start (index_le f _ _ _)))

theorem terminal (bound : Γ ⊢[PRAAx] keyBound f I S x) :
    Γ ⊢[PRAAx] index f S I x ≐ zero := by
  ipra_cases lt_or_le zero (index f S I x) as [live,done] with [bound]
  · have start := le_trans live (index_le f S I x)
    have matchKeys := Pigeonhole.pigeonhole (visit_range bound start)
    have jpos := le_trans live (index_antitone f I x matchKeys.andE₂.andE₁)
    have ipos := le_trans jpos (index_antitone f I x (le_of_lt matchKeys.andE₁))
    have same := (visit_live ipos).eqSymm.eqTrans (matchKeys.andE₂.andE₂.eqTrans (visit_live jpos))
    exact .botE _ ((index_distinct matchKeys.andE₁ jpos).impE same)
  · exact le_antisymm done (zero_le _)

#print axioms subst_keyBound
#print axioms key_lt
#print axioms terminal

end LeanProofs.IPRA.Foundations.KeyDescent
