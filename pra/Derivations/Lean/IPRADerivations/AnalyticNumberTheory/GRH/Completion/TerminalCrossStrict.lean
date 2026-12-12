import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossAdaptive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossStrictCost

/-! Strict tests on the reduced power polynomials suffice for the
archimedean price. The precision for the root computations is
selected after the quotient bounds, with a single denominator for
both tables and both sets of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 5400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalMonicExactEmbeddingCap (residualNumerator)
open TerminalCrossPairBounds (prices)
open TerminalCrossStrictCell (strict subst_strict affordable)
open TerminalCrossStrictCost (allowance subst_allowance budget)

namespace TerminalCrossStrict

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (P d F m R s r i A B C D : PTm n) :=
  (lt i r ⟶ strict P d F m R A B s) ⋏ (le r i ⟶ strict P d F m R C D s)

def line (P d h F m R s r i A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ test (cell (Syn.shift P) (var 0) (Syn.shift i))
    (Syn.shift d) (Syn.shift F) (Syn.shift m) (Syn.shift R) (Syn.shift s)
    (Syn.shift r) (Syn.shift i) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D))

def table (P d h F m R s k r A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ line (Syn.shift P) (Syn.shift d) (Syn.shift h)
    (Syn.shift F) (Syn.shift m) (Syn.shift R) (Syn.shift s) (Syn.shift r)
    (var 0) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D))

ipra_subst test [subst_strict]
ipra_subst line [subst_lt,subst_test,subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst table [subst_lt,subst_line,Syn.subst_shift,Syn.shift_subst]

theorem priced (P d h F m R N L s k r A B C D : PTm n)
    (room : Γ ⊢[PRAAx] le (allowance P d h F m R N s k B D) L)
    (tests : Γ ⊢[PRAAx] table P d h F m R s k r A B C D) :
    Γ ⊢[PRAAx] TerminalCrossReduced.table P d h F m R N L s k r A B C D := by
  unfold TerminalCrossReduced.table TerminalCrossReduced.line
  ipra_enter [hi,ht] with [room,tests] using [subst_allowance,subst_table]
  ipra_scope [i,t] sh Δ shifting [P,d,h,F,m,R,N,L,s,k,B,D]
  ipra_specialize tests at i as row with [hi] using [table,subst_line]
  ipra_specialize row at t as both with [ht] using [line,subst_cell,subst_test]
  have paid := budget P' d' h' F' m' R' N' L' s' k' i t B' D' hi ht room
  unfold TerminalCrossReduced.cellTest
  ipra_split
  · exact .impI (affordable _ _ _ _ _ _ _ _ _ _ paid.andE₁.wk (both.andE₁.wk.impE Prf.hyp0))
  · exact .impI (affordable _ _ _ _ _ _ _ _ _ _ paid.andE₂.wk (both.andE₂.wk.impE Prf.hyp0))

#print axioms priced

end TerminalCrossStrict

namespace TerminalCrossPair.Data

open TerminalCrossStrict (table priced)

variable {Γ : List (Fm PTm 1)} (a : Data)

def remainders (r : PTm 1) (b : ZT 1) (p A B C D s : PTm 1) :=
  le one a.h ⋏ le r a.k ⋏ le one s ⋏
    prices a.h a.k r p (embed (normalize (a.selected r b) a.denominator))
      (embed (normalize a.e a.denominator)) A B C D ⋏
    table a.P a.d a.h a.model.norm.F a.degree a.radius s a.k r A B C D ⋏
    table a.Q a.d a.h a.model.norm.F a.degree a.radius s a.k r A B C D

theorem at_remainders (r : PTm 1) (b : ZT 1) (p A B C D s : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r) (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (tested : Γ ⊢[PRAAx] a.tests) (checks : Γ ⊢[PRAAx] a.remainders r b p A B C D s) :
    Γ ⊢[PRAAx] (a.model.norm.ceiling r b).nonzero ⋏ (a.model.norm.ceiling r b).determinant := by
  unfold remainders at checks
  ipra_rcases checks as ⟨hh,hrk,hs,test,left,right⟩
  let F := a.model.norm.F
  let N := residualNumerator F a.degree
  let V := allowance a.P a.d a.h F a.degree a.radius N s a.k B D
  let W := allowance a.Q a.d a.h F a.degree a.radius N s a.k B D
  have leftRoom : Γ ⊢[PRAAx] le V (one+(V+W)) := le_trans (le_add_right _ _) (le_add_left _ _)
  have rightRoom : Γ ⊢[PRAAx] le W (one+(V+W)) := le_trans (le_add_left _ _) (le_add_left _ _)
  exact a.at_reduction r b p A B C D (one+(V+W)) s hr guards tested hh hrk hs
    (le_add_right _ _) test (priced _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ leftRoom left)
      (priced _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rightRoom right)

#print axioms at_remainders

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
