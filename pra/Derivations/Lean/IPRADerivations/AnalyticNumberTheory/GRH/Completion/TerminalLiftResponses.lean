import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassPrice

/-! Connect the finite lift to the observed restricted evaluator.
Use the group translate t and support index j as simultaneous input
to the program. Neither a single class choice nor the support
coefficient is inserted into the response bound. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalGramProducer (ratio)
open TerminalRestrictedPaths (paths)
open TerminalRestrictedResponse (cost responses tests)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def entry (F U m i b N X t j I D z k B P Q c d A E : PTm n) :=
  let x := pairT (pairT t j) z
  let V := paths (RationalRowSpanGaussianEmbedding.matrix F b N) U m i b N X t
  s.test I D x k B b P Q c d V j ⋏ s.price I D x k P Q A E

def row (F U m i b N X t I D z k B P Q c d A E : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift X) ⟶
    s.entry (Syn.shift F) (Syn.shift U) (Syn.shift m) (Syn.shift i)
      (Syn.shift b) (Syn.shift N) (Syn.shift X) (Syn.shift t) (var 0)
      (Syn.shift I) (Syn.shift D) (Syn.shift z) (Syn.shift k) (Syn.shift B)
      (Syn.shift P) (Syn.shift Q) (Syn.shift c) (Syn.shift d) (Syn.shift A) (Syn.shift E))

def rows (F U m i b N G X I D z k B P Q c d A E : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    s.row (Syn.shift F) (Syn.shift U) (Syn.shift m) (Syn.shift i)
      (Syn.shift b) (Syn.shift N) (Syn.shift X) (var 0)
      (Syn.shift I) (Syn.shift D) (Syn.shift z) (Syn.shift k) (Syn.shift B)
      (Syn.shift P) (Syn.shift Q) (Syn.shift c) (Syn.shift d) (Syn.shift A) (Syn.shift E))

ipra_subst entry
ipra_subst row [Syn.shift_subst,Syn.subst_shift]
ipra_subst rows [Syn.shift_subst,Syn.subst_shift]

theorem column (F U m i b N X t j I D z k B P Q c d A E : PTm n)
    (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] s.entry F U m i b N X t j I D z k B P Q c d A E) :
    Γ ⊢[PRAAx] rationalLE (cost F U m i b N X t j) (ratio A E) :=
  s.response I D (pairT (pairT t j) z) k B b P Q c d
    (paths (RationalRowSpanGaussianEmbedding.matrix F b N) U m i b N X t)
    j A E he h.andE₁ h.andE₂

theorem tests_of_rows (F U m i b N G X I D z k B P Q c d A E : PTm n)
    (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] s.rows F U m i b N G X I D z k B P Q c d A E) :
    Γ ⊢[PRAAx] tests F U m i b N G X (ratio A E) := by
  unfold tests
  ipra_enter [ht] with [h,he] using [ratio]
  ipra_specialize h at (var 0) as r with [ht] using [rows]
  unfold responses
  ipra_enter [hj] with [r,he] using [ratio]
  ipra_specialize r at (var 0) as a with [hj] using [row]
  exact s.column _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he a

#print axioms column
#print axioms tests_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
