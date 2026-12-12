import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkFixer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkPayment

/-! Two-level second moment from the link estimates at the computed
maximal fixer. The Gaussian link program uses the same clearing scale
as the panel. The final statement eliminates the panel hypothesis by
computing its integer coordinates from the original translates. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkReduction

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (recorded action)
open SpreadTranslatedArray (coordinates cost funded all_blocks)
open SpreadGreedyStack (target)
open SpreadTranslatedMoment (budget)
open SpreadRamifiedBudget (accuracy)
open SpreadMinorBudget (admissible)
open SpreadFixerExtension (peak)
open SpreadPositiveWeight (coefficient)
open SpreadFixerScore (empty)
open SpreadLinkFixer (alternatives)
open SpreadLinkPayment (main)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Tables where
  link : PTm 2
  fixer : PTm 2
  coset : PTm 2
  rank : PTm 2
  vector : PTm 2
  dual : PTm 2
  form : PTm 2
  left : PTm 2
  right : PTm 2
  kernel : PTm 2
  bad : PTm 2
  closed : PTm 2
  scalar : PTm 2

def selected (C : Coordinates) (t : Tables) (I G b k y z : PTm n) :=
  peak (coefficient C) t.fixer t.rank I G b k y z

def tests (C : Coordinates) (t : Tables) (p : PTm 2)
    (I G d y R z J b k m r q u L : PTm n) :=
  let i := selected C t I G b k y z
  admissible b q k m r ⋏ empty t.fixer G z ⋏
  alternatives C t.link p t.fixer t.coset t.rank t.vector t.dual t.form t.left t.right
    t.kernel t.bad t.closed t.scalar I G y z i J b k m r q (pairT i u) L
    (main G d (accuracy b) (accuracy b) R)

ipra_subst selected
ipra_subst tests [accuracy]

theorem from_panel (C : Coordinates) (t : Tables) (S : PTm 3) (p inv U : PTm 2)
    (I G M d y R z J b k m r q u L : PTm n)
    (rows : Γ ⊢[PRAAx] recorded C S G M d y R)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] le one L) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (h : Γ ⊢[PRAAx] tests C t p I G d y R z J b k m r q u L) :
    Γ ⊢[PRAAx] budget S G M d y (accuracy b) (accuracy b) L := by
  let i := selected C t I G b k y z
  refine SpreadLinkPayment.payment C S G M d y R L b hb hd hl rows ?_
  refine SpreadFixerReduction.second_moment C S p inv U t.fixer t.coset t.rank t.vector t.dual
    t.form t.left t.right t.kernel t.bad t.closed I G M d y R z J b k m r q (pairT i u) L _
    rows act hm hd h.andE₁ h.andE₂.andE₁ ?_
  exact SpreadLinkFixer.reduce C S p inv U t.link t.fixer t.coset t.rank t.vector t.dual
    t.form t.left t.right t.kernel t.bad t.closed t.scalar I G M d y R z i J b k m r q (pairT i u) L _
    rows act hm hd (by ipra_le! with [hb]) h.andE₂.andE₂

theorem two_level (t : Tables) (S : PTm 3) (p inv U : PTm 2)
    (I G M d y z J b k m r q u L : PTm n)
    (hg : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hy : Γ ⊢[PRAAx] target y ≐ M)
    (hw : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] le one L) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (h : Γ ⊢[PRAAx] tests (coordinates S) t p I G d y (cost S G M d y) z J b k m r q u L) :
    Γ ⊢[PRAAx] budget S G M d y (accuracy b) (accuracy b) L :=
  from_panel (coordinates S) t S p inv U I G M d y (cost S G M d y) z J b k m r q u L
    (.andI hg (.andI hy (.andI hw (.andI (funded S G M d y) (all_blocks S G M d y hg hy hw zero)))))
    act hm hd hl hb h

#print axioms two_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkReduction
