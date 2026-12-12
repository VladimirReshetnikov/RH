import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPowerCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCoefficient

/-! A power and remainder test for the complete pair of polynomial
tables. The denominator used to estimate the residual can be any
positive lower bound for the actual solver denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMetric (bounded subst_bounded)
open RationalGaussianEmbedding (embed scalarZero)
open RationalIntegerNormalization (normalize)
open RationalMonicEmbeddingUniformResidual (rootRows)
open RationalMonicExactEmbeddingCap
  (polynomial residualNumerator stageDenominator stage_payments actual_root_rows subst_polynomial)
open RationalMonicVandermondeResidual (coefficientRows)
open TerminalCrossColumn (entries)
open TerminalCrossPairBounds (prices samples columns)
open TerminalCrossPowerCell (small subst_small bound)

namespace TerminalCrossReduced

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cellTest (C d F m R N L s r i A B C' D : PTm n) :=
  (lt i r ⟶ small C d (polynomial F m) m R N L A B s) ⋏
  (le r i ⟶ small C d (polynomial F m) m R N L C' D s)

def line (P d h F m R N L s r i A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ cellTest (cell (Syn.shift P) (var 0) (Syn.shift i))
    (Syn.shift d) (Syn.shift F) (Syn.shift m) (Syn.shift R) (Syn.shift N) (Syn.shift L)
    (Syn.shift s) (Syn.shift r) (Syn.shift i) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D))

def table (P d h F m R N L s k r A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ line (Syn.shift P) (Syn.shift d) (Syn.shift h)
    (Syn.shift F) (Syn.shift m) (Syn.shift R) (Syn.shift N) (Syn.shift L) (Syn.shift s)
    (Syn.shift r) (var 0) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D))

ipra_subst cellTest [subst_small,subst_polynomial]
ipra_subst line [subst_lt,subst_cellTest,subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst table [subst_lt,subst_line,Syn.subst_shift,Syn.shift_subst]

theorem at_point (P d h F m R N L s k r A B C D z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one s)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hL : Γ ⊢[PRAAx] le one L)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (polynomial F m) z) N L)
    (t : Γ ⊢[PRAAx] table P d h F m R N L s k r A B C D) :
    Γ ⊢[PRAAx] columns P d h k r z A B C D := by
  unfold columns
  ipra_enter [hi] with [hm,hs,hB,hD,hL,hz,root] using [subst_bounded,subst_evaluate,subst_polynomial]
  have row := t.allOpen.wk.impE hi
  ipra_split <;> unfold entries
  · ipra_enter [hshort,ht] with [hm,hs,hB,hL,hz,root,row]
      using [subst_bounded,subst_evaluate,subst_polynomial,subst_line]
    ipra_specialize row at (var 0) as both with [ht] using [line,subst_cellTest,subst_cell]
    have cell := both.andE₁.impE hshort
    exact bound _ _ _ _ _ _ _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _) hs hB hL hz root cell
  · ipra_enter [haux,ht] with [hm,hs,hD,hL,hz,root,row]
      using [subst_bounded,subst_evaluate,subst_polynomial,subst_line]
    ipra_specialize row at (var 0) as both with [ht] using [line,subst_cellTest,subst_cell]
    have cell := both.andE₂.impE haux
    exact bound _ _ _ _ _ _ _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _) hs hD hL hz root cell

theorem at_roots (P Q d h F m R N L s k r A B C D X V : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one s)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le one L) (paid : Γ ⊢[PRAAx] le L V)
    (roots : Γ ⊢[PRAAx] rootRows F m X R N V)
    (left : Γ ⊢[PRAAx] table P d h F m R N L s k r A B C D)
    (right : Γ ⊢[PRAAx] table Q d h F m R N L s k r A B C D) :
    Γ ⊢[PRAAx] samples P Q d h k r X m A B C D := by
  unfold samples
  ipra_enter [hi] with [hm,hs,hB,hD,hL,paid,left,right] using [subst_table]
  have hz := roots.allOpen.wk.impE hi
  have root := bounded_radius_mono_den hL paid hz.andE₂
  exact .andI
    (at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hs hB hD hL hz.andE₁ root left)
    (at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hs hB hD hL hz.andE₁ root right)

#print axioms at_roots

end TerminalCrossReduced

namespace TerminalCrossPair.Data

open TerminalCrossReduced (table at_roots)

variable {Γ : List (Fm PTm 1)} (a : Data)

def precision (r : PTm 1) (b : ZT 1) :=
  let z := a.model.norm.ceiling r b
  let w := a.model.sample a.basis
  let K := a.model.error w
  stageDenominator z.F z.G w.P w.Q a.degree z.top z.bottom K (z.sampleClock (z.margin w.U w.V K) K)

def reduced (r : PTm 1) (b : ZT 1) (p A B C D L s : PTm 1) :=
  let F := a.model.norm.F
  let N := residualNumerator F a.degree
  le one a.h ⋏ le r a.k ⋏ le one s ⋏ le one L ⋏ le L (a.precision r b) ⋏
    prices a.h a.k r p (embed (normalize (a.selected r b) a.denominator))
      (embed (normalize a.e a.denominator)) A B C D ⋏
    table a.P a.d a.h F a.degree a.radius N L s a.k r A B C D ⋏
    table a.Q a.d a.h F a.degree a.radius N L s a.k r A B C D

theorem rows_of_reduction (r : PTm 1) (b : ZT 1) (p A B C D L s : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.reduced r b p A B C D L s) :
    Γ ⊢[PRAAx] a.rows r b p := by
  unfold reduced at h
  ipra_rcases h as ⟨hh,hr,hs,hL,paid,test,left,right⟩
  have roots := actual_root_rows a.model.norm.F a.degree (a.precision r b) hm (le_trans hL paid)
  have points := at_roots a.P a.Q a.d a.h a.model.norm.F a.degree a.radius
    (residualNumerator a.model.norm.F a.degree) L s a.k r A B C D (a.roots r b) (a.precision r b)
    hm hs test.andE₁ test.andE₂.andE₁ hL paid roots left right
  exact a.rows_of_bounds r b p A B C D (.andI hh (.andI hr (.andI test points)))

#print axioms rows_of_reduction

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
