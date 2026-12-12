import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassTrace

/-! Restrict the mean character to one level. A left inverse on
the chosen coordinates and equality of the mean values suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRestriction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (canonical_congr qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open SpreadGramError (vector vector_pair subst_vector sub_congr inner)
open SpreadMatrixTrace (same row)
open SpreadRepeatedEnergy (restrict_rows)
open SpreadClassPairing (average average_at meanEnergy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agrees (X Y f : PTm 2) (J x y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift J) ⟶
    inst2 X (var 0) (Syn.shift x) ≐ inst2 Y (inst2 f (var 0) (Syn.shift z)) (Syn.shift y))

ipra_subst agrees [Syn.subst_shift,Syn.shift_subst]

private theorem vector_entry (X : PTm 2) (J x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i J) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (vector X J x) i j ≐ inst2 X i x := by
  refine (GaussianRationalFiberVandermonde.table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,subst_inst2]

theorem agrees_at (X Y f : PTm 2) (J x y z i : PTm n)
    (e : Γ ⊢[PRAAx] agrees X Y f J x y z) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] inst2 X i x ≐ inst2 Y (inst2 f i z) y := by
  ipra_elim e at i with [hi] using [agrees]

theorem selected (X Y p f g : PTm 2) (J M G x y z : PTm n)
    (h : Γ ⊢[PRAAx] inclusion f g J M z)
    (e : Γ ⊢[PRAAx] agrees X (average Y p) f J x (pairT G y) z) :
    Γ ⊢[PRAAx] same (vector X J x)
      (rightMap (select f J M z) (vector (average Y p) M (pairT G y)) J M one) J one := by
  unfold same
  ipra_enter [hi] with [h,e] using [subst_inclusion,subst_agrees,subst_vector,subst_rightMap,subst_select]
  unfold row
  ipra_enter [hj] with [hi,h,e] using [subst_inclusion,subst_agrees,subst_vector,subst_rightMap,subst_select]
  have hk := (image _ _ _ _ _ _ h hi).andE₁
  refine ((vector_entry X _ _ _ _ hi hj).eqTrans ?_).eqTrans (select_at f _ _ _ _ _ _ _ hi hj hk).eqSymm
  have a := agrees_at _ _ _ _ _ _ _ _ e hi
  refine a.eqTrans (Prf.eqTrans ?_ (recode_congr (vector_entry _ _ _ _ _ hk hj)).eqSymm)
  exact (recode_eq _ (canonical_congr (average_at _ _ _ _ _) (qmul_canonical _ _))).eqSymm

private theorem chain (a b c : PTm n)
    (u : Γ ⊢[PRAAx] positive (qsub a b)) (v : Γ ⊢[PRAAx] positive (qsub b c)) :
    Γ ⊢[PRAAx] positive (qsub a c) := by
  refine positive_congr ?_ (positive_add _ _ u v)
  ipra_gauss_eq

theorem restrict_mean (X Y p q f g : PTm 2) (J M G x y u v z : PTm n)
    (h : Γ ⊢[PRAAx] inclusion f g J M z)
    (e : Γ ⊢[PRAAx] agrees (average X p) (average Y q) f J
      (pairT G (pairT x y)) (pairT G (pairT u v)) z)
    (total : Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy Y q M G u v))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy X p J G x y)) := by
  have rows := selected (average X p) Y q f g J M G _ (pairT u v) z h e
  have bound := restrict_rows _ _ _ _ _ _ (orthonormal f g J M z h) rows
  exact chain _ _ _ total (positive_congr
    (sub_congr (vector_pair _ _ _ _ _) (vector_pair _ _ _ _ _)) bound)

#print axioms restrict_mean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRestriction
