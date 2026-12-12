import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPayload

/-! For each label, selected column and class, use the corresponding
packet and additional parameters when constructing the jet matrices.
The branching map and final error precision can also depend on these
indices. The price parameters are common. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalLiftKernel (Program)
open TerminalLiftSigned
open TerminalRateCeiling (top bottom paid)
open TerminalRateMargin (cap)
open TerminalRestrictedResponse (tests)

structure Family where
  program : Program
  projection : PTm 2
  radius : PTm 2
  precision : PTm 2

namespace Family

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Family)

def address (l j h : PTm n) := pairT l (pairT j h)

def extraData (l j h U v : PTm n) := pairT (address l j h) (pairT U v)

def read (f : PTm 2) (l j h U v : PTm n) := inst2 f (address l j h) (pairT U v)

def observed (F U m l j h b N G X y v k W J D I H P Q : PTm n) :=
  let z := packed W J D y (extraData l j h U v)
  (s.program.withRates rates).observations F U m l b N G X I H (pairT J z) k
    (read s.projection l j h U v) P Q (read s.radius l j h U v) (read s.precision l j h U v) W

ipra_subst address
ipra_subst extraData
ipra_subst read
ipra_subst observed
ipra_subst cap [TerminalGramProducer.ratio]

theorem response (F U m l j h b N G X y v k W J D : PTm n) (i a z : ZT n)
    (hf : Γ ⊢[PRAAx] funds k W J D y i a z)
    (ho : Γ ⊢[PRAAx] s.observed F U m l j h b N G X y v k W J D
      (top J i) (bottom J i) (top J a) (bottom J a)) :
    Γ ⊢[PRAAx] tests F U m l b N G X (cap J z) := by
  have hj := hf.andE₁
  let Y := packed W J D y (extraData l j h U v)
  have ok := approved k W J D y (extraData l j h U v) i a z hf
  have cert := s.program.rows_quoted rates F U m l b N G X (top J i) (bottom J i) Y k
    (read s.projection l j h U v) (top J a) (bottom J a)
    (read s.radius l j h U v) (read s.precision l j h U v) W J _ _ _
    hj (paid J i hj) (paid J a hj) ok ho
  exact (s.program.withRates rates).tests_of_rows F U m l b N G X (top J i) (bottom J i)
    (pairT J Y) k (read s.projection l j h U v) (top J a) (bottom J a)
    (read s.radius l j h U v) (read s.precision l j h U v) (top J z) (bottom J z)
    (paid J z hj).andE₁.andE₂ cert

#print axioms response

end Family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload
