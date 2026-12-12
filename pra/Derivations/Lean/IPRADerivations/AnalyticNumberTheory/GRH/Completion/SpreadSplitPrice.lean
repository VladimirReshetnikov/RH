import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitTally

/-! Convert the integer tally into the exact scaled correlation.
An upper bound for each computed tally can then be used as
the input size of the local basis comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natScale_as_product)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianPositiveRealArithmetic (positive_congr)
open SpreadClassMass (price correlations)
open SpreadGramError (natural_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def majors (A L X B : PTm 2) (V D w b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    le (inst2 (tally A L X) (var 0) (pairT (Syn.shift V) (Syn.shift w)))
      (inst2 B (var 0) (Syn.shift b)))

ipra_subst majors [Syn.subst_shift,Syn.shift_subst]

theorem correlation_count (A L X Y Q : PTm 2) (p N s V H z y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] restrictions A L X Y Q p N s V H z y)
    (c : Γ ⊢[PRAAx] complete A L X V (survivors p N s) (pred p * H) (data p N s z)) :
    let G := survivors p N s
    let D := pred p * H
    let B := ap2 (sumF (tally A L X)) D (pairT V (data p N s z))
    Γ ⊢[PRAAx] qmul (naturalPoint D) (correlations Y conjugate G G (parameters p N s) y) ≐
      naturalPoint (V * B) := by
  intro G D B
  have e := (reordered A L X Y Q p N s V H z y f h).eqSymm
  have k := (counted A L X p N s V H z f.andE₁ c).eqTrans (natural_point_mul V B)
  exact (natScale_as_product _ _).eqSymm.eqTrans (e.eqTrans k)

theorem tally_bound (A L X B : PTm 2) (V D w b : PTm n)
    (h : Γ ⊢[PRAAx] majors A L X B V D w b) :
    Γ ⊢[PRAAx] le (V * ap2 (sumF (tally A L X)) D (pairT V w)) (V * ap2 (sumF B) D b) := by
  ipra_sum_lin on D [hi]
  exact mul_le_mul_left _ (h.allOpen.wk.impE hi)

theorem correlation_price (A L X Y Q B : PTm 2) (p N s V H z y b : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] restrictions A L X Y Q p N s V H z y)
    (c : Γ ⊢[PRAAx] complete A L X V (survivors p N s) (pred p * H) (data p N s z))
    (m : Γ ⊢[PRAAx] majors A L X B V (pred p * H) (data p N s z) b) :
    let G := survivors p N s
    let D := pred p * H
    Γ ⊢[PRAAx] price (V * ap2 (sumF B) D b) D (correlations Y conjugate G G (parameters p N s) y) := by
  intro G D
  have e := correlation_count _ _ _ _ _ _ _ _ _ _ _ _ f h c
  exact positive_congr (qsub_congr (.eqRefl _) e.eqSymm)
    (natural_order _ _ (tally_bound _ _ _ _ _ _ _ _ m))

#print axioms correlation_count
#print axioms tally_bound
#print axioms correlation_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
