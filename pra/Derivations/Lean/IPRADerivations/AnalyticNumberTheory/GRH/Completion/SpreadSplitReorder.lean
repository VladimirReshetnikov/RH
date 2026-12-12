import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitRows

/-! Sum first over the flag support, then over conjugating
matrices, then over dual pairs. This order exposes the count
of admissible changes of basis for each fixed dual pair. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (row rowBody row_entry)
open SpreadClassMass (entry table subst_table)
open GaussianRationalFubini (rowFirst)
open GaussianRationalNaturalScale (natScale natScale_as_product subst_naturalPoint)
open SpreadClassMass (correlations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def line (A L X : PTm 2) : PTm 3 :=
  row (grid A L X) (var 0) (fstT (var 2)) (pairT (var 1) (sndT (var 2)))

def total (A L X : PTm 2) (p N s V H z : PTm n) :=
  rowFirst (line A L X) (pred p * H) (survivors p N s) (pairT V (data p N s z))

ipra_subst total [GaussianRationalFubini.subst_rowFirst]

theorem line_at (A L X : PTm 2) (d g V w : PTm n) :
    Γ ⊢[PRAAx] inst3 (line A L X) d g (pairT V w) ≐ row (grid A L X) d V (pairT g w) := by
  ipra_eval [line,GaussianRationalFubini.subst_row]

theorem by_group (A L X : PTm 2) (D g V w : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (line A L X) g D (pairT V w) ≐
      rowFirst (grid A L X) D V (pairT g w) := by
  ipra_qsum_congr [hd]
  exact line_at _ _ _ _ _ _ _

theorem reordered (A L X Y Q : PTm 2) (p N s V H z y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] restrictions A L X Y Q p N s V H z y) :
    let G := survivors p N s
    Γ ⊢[PRAAx] total A L X p N s V H z ≐
      natScale (pred p * H) (correlations Y conjugate G G (parameters p N s) y) := by
  intro G
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (natScale_as_product _ _).eqSymm
  unfold G correlations
  ipra_qsum_congr [hg] with [f,h] using [subst_data,subst_table,subst_parameters,subst_survivors,
    subst_naturalPoint,subst_field,subst_restrictions]
  exact (by_group _ _ _ _ _ _ _).eqTrans ((cleared_row _ _ _ _ _ _ _ _ _ _ _ _ _ f hg h).eqTrans
    (natScale_as_product _ _))

#print axioms line_at
#print axioms by_group
#print axioms reordered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
