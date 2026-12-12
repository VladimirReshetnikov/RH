import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPaddingForm

/-! An isometry between the leading blocks extends by the identity
when the added forms agree on the tail. The compatibility condition
is only on the tail and is independent of the chosen isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode subst_recode)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def endRow (T S M N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift M) (var 0) ⟶
    recode (cell (Syn.shift T) (Syn.shift i) (var 0)) ≐ cell (Syn.shift S) (Syn.shift i) (var 0))

def agree (T S M N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift M) (var 0) ⟶
    endRow (Syn.shift T) (Syn.shift S) (Syn.shift M) (Syn.shift N) (var 0))

ipra_subst endRow [Syn.subst_shift,Syn.shift_subst,subst_recode,subst_cell]
ipra_subst agree [Syn.subst_shift,Syn.shift_subst,subst_endRow]

variable {X T S A B M N i j : PTm n}

theorem tail_at (u : Γ ⊢[PRAAx] agree T S M N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (a : Γ ⊢[PRAAx] le M i) (b : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] recode (cell T i j) ≐ cell S i j := by
  have r : Γ ⊢[PRAAx] endRow T S M N i := by ipra_elim u at i with [hi,a] using [subst_endRow]
  ipra_elim r at j with [hj,b] using [subst_recode,subst_cell]

theorem isometric_at (h : Γ ⊢[PRAAx] le M N)
    (t : Γ ⊢[PRAAx] block T A M N) (s : Γ ⊢[PRAAx] block S B M N)
    (u : Γ ⊢[PRAAx] agree T S M N) (v : Γ ⊢[PRAAx] same (pull A X M) B M M)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (pull T (pad X M N) N) i j ≐ cell S i j := by
  have g := pull_block X h t
  ipra_rcases lt_or_le i M as a | b with [g,s,u,v,hi,hj]
  · ipra_rcases lt_or_le j M as c | d with [g,s,a,hj,v]
    · exact (SpreadMatrixTrace.read g.andE₁ a c).eqTrans ((SpreadMatrixTrace.read v a c).eqTrans
        (SpreadMatrixTrace.read s.andE₁ a c).eqSymm)
    · exact (mixed_at g a hj d).andE₁.eqTrans (mixed_at s a hj d).andE₁.eqSymm
  · ipra_rcases lt_or_le j M as c | d with [g,s,b,u,hi,hj]
    · exact (mixed_at g c hi b).andE₂.eqTrans (mixed_at s c hi b).andE₂.eqSymm
    · exact (last_square T X hi hj b d).eqTrans (tail_at u hi hj b d)

theorem isometric (h : Γ ⊢[PRAAx] le M N)
    (t : Γ ⊢[PRAAx] block T A M N) (s : Γ ⊢[PRAAx] block S B M N)
    (u : Γ ⊢[PRAAx] agree T S M N) (v : Γ ⊢[PRAAx] same (pull A X M) B M M) :
    Γ ⊢[PRAAx] same (pull T (pad X M N) N) S N N := by
  ipra_enter [hi,hj] with [h,t,s,u,v] using [subst_block,subst_agree,subst_same,subst_pull,
    subst_pad,subst_cell]
  exact isometric_at h t s u v hi hj

#print axioms isometric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding
