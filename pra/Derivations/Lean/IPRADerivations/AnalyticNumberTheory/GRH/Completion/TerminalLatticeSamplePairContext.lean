import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairTranslate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextBounded

/-! In a maximal consistent family, proving conjugacy separately
for each translate and entry suffices. The bounds may depend on
the input and need not be dominated by a standard numeral. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded boundedSyntax qsub)
open GaussianRationalFiberVandermonde (table_lookup)
open SpreadTranslatedTable (translate subst_translate)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open TerminalContext (Uses Consistent close all_of_instances)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowSyntax (X Y k E R i : PTm n) : BFm n :=
  .all k (boundedSyntax
    (qsub (point (cell (Syn.shift X) (Syn.shift i) (var 0))) (cell (Syn.shift Y) (Syn.shift i) (var 0)))
    (Syn.shift E) (Syn.shift R))

private def fitSyntax (X Y h k E R : PTm n) : BFm n :=
  .all h (rowSyntax (Syn.shift X) (Syn.shift Y) (Syn.shift k) (Syn.shift E) (Syn.shift R) (var 0))

variable {Ω : Set (Fm PTm n)} (max : Maximal Consistent Ω)
include max

theorem fits_of_cells (X Y h k E R : PTm n)
    (p : ∀ i j : PTm n, lt i h ∈ Ω → lt j k ∈ Ω →
      distanceBounded (point (cell X i j)) (cell Y i j) E R ∈ Ω) :
    fits true X Y h k E R ∈ Ω := by
  refine all_of_instances (rowSyntax (Syn.shift X) (Syn.shift Y) (Syn.shift k)
    (Syn.shift E) (Syn.shift R) (var 0)) h max ?_
  intro i hi
  change (fitRow true (Syn.shift X) (Syn.shift Y) (Syn.shift k) (Syn.shift E)
    (Syn.shift R) (var 0)).subst (Syn.inst i) ∈ Ω
  simp only [subst_fitRow,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  let A : BFm (n+1) := boundedSyntax
    (qsub (point (cell (Syn.shift X) (Syn.shift i) (var 0))) (cell (Syn.shift Y) (Syn.shift i) (var 0)))
    (Syn.shift E) (Syn.shift R)
  refine all_of_instances A k max ?_
  intro j hj
  change (distanceBounded (point (cell (Syn.shift X) (Syn.shift i) (var 0)))
    (cell (Syn.shift Y) (Syn.shift i) (var 0)) (Syn.shift E) (Syn.shift R)).subst (Syn.inst j) ∈ Ω
  simpa only [subst_distanceBounded,subst_point,subst_cell,Syn.subst_inst_shift,Syn.subst_var,
    Syn.inst_zero] using p i j hi hj

theorem translate_fits_of_entries (T T' : PTm 3) (a h d y E R : PTm n)
    (p : ∀ g i j : PTm n, le g a ∈ Ω → lt i h ∈ Ω → lt j d ∈ Ω →
      distanceBounded (point (inst3 T' i j (pairT g y))) (inst3 T i j (pairT g y)) E R ∈ Ω) :
    translateFits T T' a h d y E R ∈ Ω := by
  let F := fun C => translate C (Syn.shift h) (Syn.shift d) (var 0) (Syn.shift y)
  let A := fitSyntax (F T') (F T) (Syn.shift h) (Syn.shift d) (Syn.shift E) (Syn.shift R)
  have all : formula (.all (succ a) A) ∈ Ω := by
    refine all_of_instances _ _ max ?_
    intro g hg
    have leq : le g a ∈ Ω :=
      close max (Γ := [lt g (succ a)]) (by simp [Uses,hg]) (Order.le_of_lt_succ Prf.hyp0)
    change (fits true (F T') (F T) (Syn.shift h) (Syn.shift d) (Syn.shift E)
      (Syn.shift R)).subst (Syn.inst g) ∈ Ω
    simp only [F,subst_fits,subst_translate,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    refine fits_of_cells max _ _ _ _ _ _ ?_
    intro i j hi hj
    have d₀ := p g i j leq hi hj
    refine close max (Γ := [lt i h, lt j d, distanceBounded (point (inst3 T' i j (pairT g y)))
      (inst3 T i j (pairT g y)) E R]) (by simp [Uses,hi,hj,d₀]) ?_
    exact distance_congr (point_congr (table_lookup T' h d _ i j Prf.hyp0 Prf.hyp1).eqSymm)
      (table_lookup T h d _ i j Prf.hyp0 Prf.hyp1).eqSymm (.eqRefl _) (.eqRefl _) Prf.hyp2
  refine close max (Γ := [formula (.all (succ a) A)]) (by simp [Uses,all]) ?_
  have row : [formula (.all (succ a) A)] ⊢[PRAAx] formula (.all (succ a) A) := Prf.hyp0
  refine .allI (.impI (row.allOpen.wk.impE ?_))
  simp only [Syn.shift,PTm.subst_succ]
  exact Order.lt_succ_of_le Prf.hyp0

#print axioms fits_of_cells
#print axioms translate_fits_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
