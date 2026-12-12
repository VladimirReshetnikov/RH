import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerReduction

/-! Link bounds at one fixer. The terminal alternative counts scalar
cosets by the identity coefficient. The proper alternative uses the
complement of the failed minors and the two vector extensions. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFixer

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (recorded action)
open SpreadPositiveWeight (coefficient)
open SpreadLinkScalar (amount full)
open SpreadLinkEnergy (energy panel panel_energy gap off_bound open_bound)
open SpreadFixerAbsorption (remainder)
open SpreadFixerScore (multiplier terminal opened)
open SpreadFixerGram (cosets)
open SpreadFixerClosed (family)
open SpreadFixerReduction (caseAt)
open SpreadMinorUnion (covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residual (C : Coordinates) (B f h : PTm 2) (G y z u P b A : PTm n) :=
  le (pw b (num 30)*(P*energy (gap (panel C) B) f (remainder h) G y z u)) A

def all_places (C : Coordinates) (B f scalar : PTm 2) (G y z u P b A : PTm n) :=
  le (two*(P*amount C f scalar G y z u)) A ⋏
  le (num 8*(P*energy B f (remainder scalar) G y z u)) A ⋏ residual C B f scalar G y z u P b A

def open_places (C : Coordinates) (B f closed : PTm 2) (G y z u P b A : PTm n) :=
  le (pw b (num 4)*(P*energy B f (remainder closed) G y z u)) ((pw b (num 4)+one)*A) ⋏
    residual C B f closed G y z u P b A

def alternatives (C : Coordinates) (B p f c rank a e D X Y K bad closed scalar : PTm 2)
    (I G y z i J b k m r q u F A : PTm n) :=
  let P := multiplier rank b k z i F
  all_places C B f scalar G y (pairT i z) u P b A ⋎
  (le one J ⋏ cosets p f c G J y (pairT i z) ⋏
    family p f rank a e D X Y K bad I G q m r y z i u ⋏ covers bad closed G m u ⋏
    open_places C B f closed G y (pairT i z) u P b A)

ipra_subst residual
ipra_subst all_places
ipra_subst open_places
ipra_subst alternatives

private theorem combine (W O S P A : PTm n)
    (h : Γ ⊢[PRAAx] le W (O+S))
    (off : Γ ⊢[PRAAx] le (two*(P*O)) A)
    (scalar : Γ ⊢[PRAAx] le (two*(P*S)) A) :
    Γ ⊢[PRAAx] le (P*W) A := by
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le 2*𝔞 P*sl h + sl off + sl scalar

theorem full_at (C : Coordinates) (S : PTm 3) (p inv U B f rank scalar : PTm 2)
    (G M d y R z i u b k F A : PTm n)
    (rows : Γ ⊢[PRAAx] recorded C S G M d y R)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le two b)
    (t : Γ ⊢[PRAAx] all_places C B f scalar G y (pairT i z) u (multiplier rank b k z i F) b A) :
    Γ ⊢[PRAAx] terminal (coefficient C) f rank G b k y z i F A :=
  combine _ _ _ _ _ (full C S p inv U f scalar G M d y R (pairT i z) u rows act hm hd)
    (off_bound (panel C) B f (remainder scalar) _ _ _ _ _ b _ hb t.andE₂.andE₁ t.andE₂.andE₂) t.andE₁

theorem open_at (C : Coordinates) (B f rank closed : PTm 2)
    (G y z i u b k F A : PTm n)
    (hd : Γ ⊢[PRAAx] le one (fstT (sndT y)))
    (hb : Γ ⊢[PRAAx] le two b)
    (t : Γ ⊢[PRAAx] open_places C B f closed G y (pairT i z) u (multiplier rank b k z i F) b A) :
    Γ ⊢[PRAAx] opened (coefficient C) f rank closed G b k y z i u F A :=
  le_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _)
    (panel_energy C f (remainder closed) G y (pairT i z) u hd))) (.eqRefl _)
      (open_bound (panel C) B f (remainder closed) _ _ _ _ _ b _ hb t.andE₁ t.andE₂)

theorem reduce (C : Coordinates) (S : PTm 3) (p inv U B f c rank a e D X Y K bad closed scalar : PTm 2)
    (I G M d y R z i J b k m r q u F A : PTm n)
    (rows : Γ ⊢[PRAAx] recorded C S G M d y R)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le two b)
    (t : Γ ⊢[PRAAx] alternatives C B p f c rank a e D X Y K bad closed scalar I G y z i J b k m r q u F A) :
    Γ ⊢[PRAAx] caseAt C p f c rank a e D X Y K bad closed I G y z i J b k m r q u F A := by
  refine .orE t (.orI₁ ?_) (.orI₂ ?_)
  · exact full_at C S p inv U B f rank scalar G M d y R z i u b k F A
      rows.wk act.wk hm.wk hd.wk hb.wk .hyp0
  have hw := le_congr (.eqRefl _) rows.andE₂.andE₂.andE₁.eqSymm hd
  refine .andI Prf.hyp0.andE₁ (.andI Prf.hyp0.andE₂.andE₁ (.andI Prf.hyp0.andE₂.andE₂.andE₁
    (.andI Prf.hyp0.andE₂.andE₂.andE₂.andE₁ ?_)))
  exact open_at C B f rank closed G y z i u b k F A hw.wk hb.wk Prf.hyp0.andE₂.andE₂.andE₂.andE₂

#print axioms reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFixer
