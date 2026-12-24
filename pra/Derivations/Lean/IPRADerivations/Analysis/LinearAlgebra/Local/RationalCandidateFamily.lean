import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedCandidate
import IPRADerivations.Foundations.SignedLexMinimum

/-! # Minimizing a finite list of balanced candidates

A balanced seed supplies a fallback at every rejected index. The list
is never empty, even if several indices represent the same column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.SignedLex (lex subst_lex leastIndex subst_leastIndex
  leastIndex_lt leastIndex_le)
open RationalColumnComparison (reader)
open RationalColumnSearch (index_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n}

def selectionData (E e d D C X : PTm n) :=
  pairT (pairT E e) (pairT (pairT d D) (pairT C X))

def candidateBody : PTm 2 :=
  let alg := fstT (var 1 : PTm 2)
  let dims := fstT (sndT (var 1 : PTm 2))
  let seed := sndT (sndT (var 1 : PTm 2))
  candidate (fstT alg) (sndT alg) (fstT dims) (sndT dims) (fstT seed) (sndT seed) (var 0)

def candidateIndex (E e d D C X : PTm n) :=
  leastIndex reader candidateBody (trials d D C) d (selectionData E e d D C X)

def minimum (E e d D C X : PTm n) :=
  candidate E e d D C X (candidateIndex E e d D C X)

ipra_subst selectionData [subst_pairT]
ipra_subst candidateIndex [subst_leastIndex,subst_trials,subst_selectionData]
ipra_subst minimum [subst_candidate,subst_candidateIndex]

theorem candidate_at (E e d D C X k : PTm n) :
    Γ ⊢[PRAAx] inst2 candidateBody k (selectionData E e d D C X) ≐ candidate E e d D C X k := by
  ipra_eval! [candidateBody,selectionData,subst_candidate]

theorem candidateIndex_lt (E e d D C X : PTm n) :
    Γ ⊢[PRAAx] lt (candidateIndex E e d D C X) (trials d D C) :=
  leastIndex_lt _ _ _ _ (lt_of_le_of_lt (zero_le _) (index_lt X d (transitionBound d D C)))

private theorem lex_replace {A B : PTm n} (a : Γ ⊢[PRAAx] A ≐ X) (b : Γ ⊢[PRAAx] B ≐ Y)
    (h : Γ ⊢[PRAAx] lex reader A B d) : Γ ⊢[PRAAx] lex reader X Y d := by
  ipra_rw [← a,← b] using [subst_lex]
  exact h

theorem candidate_le (E e X : PTm n) (hk : Γ ⊢[PRAAx] lt k (trials d D C)) :
    Γ ⊢[PRAAx] lex reader (minimum E e d D C X) (candidate E e d D C X k) d :=
  lex_replace (candidate_at E e d D C X (candidateIndex E e d D C X))
    (candidate_at E e d D C X k)
    (leastIndex_le reader candidateBody d (selectionData E e d D C X) hk)

#print axioms candidate_at
#print axioms candidateIndex_lt
#print axioms candidate_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
