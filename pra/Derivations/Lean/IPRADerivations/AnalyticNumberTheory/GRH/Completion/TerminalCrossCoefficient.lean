import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPairBounds

/-! A sufficient test on the original rational coefficients.
Use the Horner size over the solver disk with its own denominator,
so every embedding and every solver precision are covered at once. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianExactMonicSampleSeparation (sourceRadius)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalVariableHornerBudget
  (size denominator size_prefix denominator_positive subst_size subst_denominator)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalMonicEmbeddingUniformResidual (rootRows)
open RationalMonicExactEmbeddingCap (polynomial residualNumerator stage_payments actual_root_rows)
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients)
open TerminalCrossColumn (entries)
open TerminalCrossPairBounds (prices samples columns)
open TerminalCrossPolynomial (value)

namespace TerminalCrossCoefficient

variable {n : ℕ} {Γ : List (Fm PTm n)}

def small (P d R A B : PTm n) :=
  let G := coefficients P (succ d)
  le (size G R (length G)*B) (A*denominator G)

def column (P d h i R A B : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ small (cell (Syn.shift P) (var 0) (Syn.shift i))
    (Syn.shift d) (Syn.shift R) (Syn.shift A) (Syn.shift B))

def table (P d h k r R A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶
    ((lt (var 0) (Syn.shift r) ⟶ column (Syn.shift P) (Syn.shift d) (Syn.shift h)
      (var 0) (Syn.shift R) (Syn.shift A) (Syn.shift B)) ⋏
     (le (Syn.shift r) (var 0) ⟶ column (Syn.shift P) (Syn.shift d) (Syn.shift h)
      (var 0) (Syn.shift R) (Syn.shift C) (Syn.shift D))))

ipra_subst small [subst_size,subst_length,subst_coefficients,subst_denominator]
ipra_subst column [subst_lt,subst_small,subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst table [subst_lt,subst_le,subst_column,Syn.subst_shift,Syn.shift_subst]

theorem bound (P d z R A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z R one) (h : Γ ⊢[PRAAx] small P d R A B) :
    Γ ⊢[PRAAx] bounded (value P d z) A B :=
  bounded_radius_mono _ _ _ _ _ (denominator_positive (coefficients P (succ d))) hB h
    (size_prefix _ _ _ _ hz (le_refl _))

theorem cells (P d h i z R A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z R one) (s : Γ ⊢[PRAAx] column P d h i R A B) :
    Γ ⊢[PRAAx] entries P d h i z A B := by
  unfold entries
  ipra_enter [ht] with [hB,hz] using [subst_bounded]
  exact bound _ _ _ _ _ _ hB hz (s.allOpen.wk.impE ht)

theorem at_point (P d h k r z R A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z R one) (s : Γ ⊢[PRAAx] table P d h k r R A B C D) :
    Γ ⊢[PRAAx] columns P d h k r z A B C D := by
  unfold columns
  ipra_enter [hi] with [hB,hD,hz] using [subst_bounded]
  have pair := s.allOpen.wk.impE hi
  exact .andI (.impI (cells _ _ _ _ _ _ _ _ hB.wk hz.wk (pair.andE₁.wk.impE Prf.hyp0)))
    (.impI (cells _ _ _ _ _ _ _ _ hD.wk hz.wk (pair.andE₂.wk.impE Prf.hyp0)))

theorem at_roots (P Q d h k r F X m R A B C D U V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (roots : Γ ⊢[PRAAx] rootRows F m X R U V)
    (s : Γ ⊢[PRAAx] table P d h k r R A B C D)
    (t : Γ ⊢[PRAAx] table Q d h k r R A B C D) :
    Γ ⊢[PRAAx] samples P Q d h k r X m A B C D := by
  unfold samples
  ipra_enter [hi] with [hB,hD,s,t] using [subst_table]
  have hz := (roots.allOpen.wk.impE hi).andE₁
  exact .andI (at_point _ _ _ _ _ _ _ _ _ _ _ hB hD hz s) (at_point _ _ _ _ _ _ _ _ _ _ _ hB hD hz t)

#print axioms at_roots

end TerminalCrossCoefficient

namespace TerminalCrossPair.Data

open TerminalCrossCoefficient (table at_roots)

variable {Γ : List (Fm PTm 1)} (a : Data)

def radius := sourceRadius (polynomial a.model.norm.F a.degree)

def sizes (r : PTm 1) (b : ZT 1) (p A B C D : PTm 1) :=
  le one a.h ⋏ le r a.k ⋏
    prices a.h a.k r p (embed (normalize (a.selected r b) a.denominator))
      (embed (normalize a.e a.denominator)) A B C D ⋏
    table a.P a.d a.h a.k r a.radius A B C D ⋏
    table a.Q a.d a.h a.k r a.radius A B C D

theorem rows_of_sizes (r : PTm 1) (b : ZT 1) (p A B C D : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.sizes r b p A B C D) :
    Γ ⊢[PRAAx] a.rows r b p := by
  let z := a.model.norm.ceiling r b
  let s := a.model.sample a.basis
  let K := a.model.error s
  let t := z.sampleClock (z.margin s.U s.V K) K
  have pay := stage_payments (Γ := Γ) z.F z.G s.P s.Q a.degree z.top z.bottom K t
  have roots := actual_root_rows z.F a.degree _ hm pay.andE₁
  unfold sizes at h
  ipra_rcases h as ⟨hh,hr,test,left,right⟩
  have points := at_roots a.P a.Q a.d a.h a.k r z.F (a.roots r b) a.degree a.radius A B C D
    (residualNumerator z.F a.degree) _ test.andE₁ test.andE₂.andE₁ roots left right
  exact a.rows_of_bounds r b p A B C D (.andI hh (.andI hr (.andI test points)))

#print axioms rows_of_sizes

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
