import IPRADerivations.Algebra.FiniteSeries.WordRows

/-! # Expand the product at a fixed outer tuple of row indices -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open Coefficients
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two bounds M and K count rows and columns. J is a length-L
tuple of row indices. Its term is a sum over the K^L possible column tuples. -/
def gridData (d U q F R S L M K x : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT d U) (pairT (pairT L M) (pairT K x)))
omit [Coefficients] in
ipra_subst gridData

def gridBody (g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let u := fstT (sndT (sndT (var 1)))
  let v := sndT (sndT (sndT (var 1)))
  let N := wordLength (fstT c) (sndT c)
  let y := rowChoiceData (fstT c) (sndT c) (fstT a) (sndT a) (sndT u) (var 0) (sndT v)
  jetSum (tupleBody (rowChoice g)) (fstT a) (sndT a) N (pw (fstT v) (fstT u))
    (tupleData (fstT a) (sndT a) (fstT b) (sndT b) N (fstT u) (fstT v) y)

theorem grid_body_at (g : PTm 2) (d U q F R S L M K x J : PTm n) :
    let N := wordLength d U
    Γ ⊢[PRAAx] inst2 (gridBody g) J (gridData d U q F R S L M K x) ≐
      jetSum (tupleBody (rowChoice g)) q F N (pw K L)
        (tupleData q F R S N L K (rowChoiceData d U q F M J x)) := by
  ipra_eval [gridBody,gridData,subst_jetSum,subst_tupleData,subst_rowChoiceData,subst_wordLength,pw]

theorem grid_row (g : PTm 2) (d U q F M K J x i : PTm n) :
    let z := wordLiftData d U q F (wordRowData d U q F K x)
    Γ ⊢[PRAAx] inst2 (choiceBody (repeatRow (wordLift (wordRowBody g)))) i (choiceData M J z) ≐
      jetSum (rowChoice g) q F (wordLength d U) K (pairT i (rowChoiceData d U q F M J x)) := by
  intro z
  refine (repeat_choice_at _ _ _ _ _).eqTrans ?_
  refine (word_lift_at _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [word_row_at] using [subst_wordTable]
  refine (word_table_sum _ _ _ _ _ _ _).eqTrans ?_
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hv] using [subst_wordLiftData,subst_rowChoiceData,subst_digit]
  exact (row_choice_at _ _ _ _ _ _ _ _ _ _).eqSymm

theorem grid_tuple (g : PTm 2) (d U q F R S L M K x J : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let N := wordLength d U
    let z := wordLiftData d U q F (wordRowData d U q F K x)
    Γ ⊢[PRAAx] inst2 (tupleBody (repeatRow (wordLift (wordRowBody g)))) J (tupleData q F R S N L M z) ≐
      inst2 (gridBody g) J (gridData d U q F R S L M K x) := by
  refine (tuple_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (grid_body_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine jet_product_sums _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [_hi] using [subst_choiceData,subst_wordLiftData,subst_wordRowData,subst_wordLength,
    subst_rowChoiceData,subst_jetSum,subst_inst2]
  exact grid_row _ _ _ _ _ _ _ _ _ _

#print axioms grid_body_at
#print axioms grid_row
#print axioms grid_tuple

end LeanProofs.IPRA.Algebra.FiniteSeries
