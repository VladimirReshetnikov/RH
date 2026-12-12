import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftQuoteBound

/-! Pull the log calculation out of both observation binders. At each
translate and support index we retain the local matrix estimates,
the final observation and the class count, without a product price
or any comparison of logarithms. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalLiftSigned
open TerminalLiftTuple (small)
open TerminalRateCeiling (under top bottom)
open TerminalRestrictedPaths (paths)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def observation (F U m l b N X t j I H z k B P Q c d W : PTm n) :=
  let x := pairT (pairT t j) z
  let V := paths (RationalRowSpanGaussianEmbedding.matrix F b N) U m l b N X t
  s.test I H x k B b P Q c d V j ⋏ small s.radix x k (classes W)

def observedRow (F U m l b N X t I H z k B P Q c d W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift X) ⟶
    s.observation (Syn.shift F) (Syn.shift U) (Syn.shift m) (Syn.shift l)
      (Syn.shift b) (Syn.shift N) (Syn.shift X) (Syn.shift t) (var 0)
      (Syn.shift I) (Syn.shift H) (Syn.shift z) (Syn.shift k) (Syn.shift B)
      (Syn.shift P) (Syn.shift Q) (Syn.shift c) (Syn.shift d) (Syn.shift W))

def observations (F U m l b N G X I H z k B P Q c d W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    s.observedRow (Syn.shift F) (Syn.shift U) (Syn.shift m) (Syn.shift l)
      (Syn.shift b) (Syn.shift N) (Syn.shift X) (var 0)
      (Syn.shift I) (Syn.shift H) (Syn.shift z) (Syn.shift k) (Syn.shift B)
      (Syn.shift P) (Syn.shift Q) (Syn.shift c) (Syn.shift d) (Syn.shift W))

ipra_subst observation
ipra_subst observedRow [Syn.shift_subst,Syn.subst_shift]
ipra_subst observations [Syn.shift_subst,Syn.subst_shift]

theorem rows_quoted (r : ZB) (F U m l b N G X I H y k B P Q c d W J : PTm n) (i a z : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hi : Γ ⊢[PRAAx] under I H J i)
    (hb : Γ ⊢[PRAAx] under P Q J a)
    (hz : Γ ⊢[PRAAx] within r y J k W i a z)
    (obs : Γ ⊢[PRAAx] (s.withRates r).observations F U m l b N G X I H (pairT J y) k B P Q c d W) :
    Γ ⊢[PRAAx] (s.withRates r).rows F U m l b N G X I H (pairT J y) k B P Q c d
      (top J z) (bottom J z) := by
  unfold rows
  ipra_enter [ht] with [obs,hj,hi,hb,hz]
  ipra_specialize obs at (var 0) as h with [ht] using [observations]
  unfold row
  ipra_enter [hx] with [h,hj,hi,hb,hz]
  ipra_specialize h at (var 0) as p with [hx] using [observedRow]
  exact .andI p.andE₁ (s.quoted_price r _ _ _ _ _ _ _ _ _ _ _ _ hj p.andE₂ hi hb hz)

#print axioms rows_quoted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
