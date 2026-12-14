import IPRADerivations.Algebra.FiniteSeries.TupleProduct
import IPRADerivations.Foundations.RuntimeWordAppend

/-! # Choosing one table per position using a radix word -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append digit_new digit_before)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def choiceData (M w y : PTm n) := pairT (pairT M w) y
omit [Coefficients] in
ipra_subst choiceData

/-- The row i of g is read at the i-th digit of w. -/
def choiceBody (g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  inst2 g (digit (fstT a) (sndT a) (var 0)) (pairT (var 0) (sndT (var 1)))

omit [Coefficients] in
theorem choice_at (g : PTm 2) (M w y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (choiceBody g) i (choiceData M w y) ≐
      inst2 g (digit M w i) (pairT i y) := by
  ipra_eval [choiceBody,choiceData,subst_inst2,subst_digit]
  have a := fst_pair (Γ := Γ) (pairT M w) y
  refine congrInst2 g ?_ (congrPairT (.eqRefl i) (snd_pair _ _))
  unfold choiceData
  ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [a.fstE,a.sndE,.eqRefl i]

def tupleData (q F R S N L M y : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N L) (pairT M y))
omit [Coefficients] in
ipra_subst tupleData

/-- One summand for the word w, namely the product of its selected factors. -/
def tupleBody (g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  jetProduct (choiceBody g) (fstT a) (sndT a) (fstT b) (sndT b)
    (fstT c) (sndT c) (choiceData (fstT d) (var 0) (sndT d))

theorem tuple_at (g : PTm 2) (q F R S N L M y w : PTm n) :
    Γ ⊢[PRAAx] inst2 (tupleBody g) w (tupleData q F R S N L M y) ≐
      jetProduct (choiceBody g) q F R S N L (choiceData M w y) := by
  ipra_eval [tupleBody,tupleData,subst_jetProduct,subst_choiceData]

private theorem tuple_prefix (g : PTm 2) (q F R S N L M y w v : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] jetProduct (choiceBody g) q F R S N L (choiceData M (append M L w v) y) ≐
      jetProduct (choiceBody g) q F R S N L (choiceData M w y) := by
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hm] using [subst_choiceData,append]
  refine (choice_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (choice_at _ _ _ _ _).eqSymm)
  exact congrInst2 g (digit_before _ _ _ _ _ hm hi) (.eqRefl _)

/-- Adjoining the top digit v appends exactly the v-th factor of row L.
The guard on v supplies positivity of the radix. -/
theorem tuple_append (g : PTm 2) (q F R S N L M y w v : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw M L)) (hv : Γ ⊢[PRAAx] lt v M) :
    Γ ⊢[PRAAx] inst2 (tupleBody g) (pw M L * v + w) (tupleData q F R S N (succ L) M y) ≐
      jetMul q F R S N (inst2 (tupleBody g) w (tupleData q F R S N L M y))
        (inst2 g v (pairT L y)) := by
  have hm := le_trans (Common.one_le_succ v) hv
  have e : Γ ⊢[PRAAx] pw M L * v + w ≐ append M L w v := by unfold append; ipra_ring
  refine (congrInst2 _ e (.eqRefl _)).eqTrans ((tuple_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine (jet_product_succ _ _ _ _ _ _ _ _).eqTrans (jet_mul_congr _ _ _ _ _ ?_ ?_)
  · exact (tuple_prefix _ _ _ _ _ _ _ _ _ _ _ hm).eqTrans (tuple_at _ _ _ _ _ _ _ _ _ _).eqSymm
  · exact (choice_at _ _ _ _ _).eqTrans (congrInst2 _ (digit_new _ _ _ _ hm hw hv) (.eqRefl _))

#print axioms choice_at
#print axioms tuple_at
#print axioms tuple_append

end LeanProofs.IPRA.Algebra.FiniteSeries
