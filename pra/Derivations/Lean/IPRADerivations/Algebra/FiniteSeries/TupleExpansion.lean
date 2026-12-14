import IPRADerivations.Algebra.FiniteSeries.TupleSums

/-! # Expanding products of sums of finite coefficient tables

Each position may have a different row. The little-endian word w
indexes one choice from each row. Rows of width zero are allowed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Expand a product of row sums into the sum over all M^L choices. -/
theorem jet_product_sums (f g : PTm 2) (q F R S N L M x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ jetSum g (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (Syn.shift M) (pairT (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetProduct f q F R S N L x ≐
      jetSum (tupleBody g) q F N (pw M L) (tupleData q F R S N L M y) := by
  ipra_induct_upto L using [subst_jetProduct,subst_jetSum,subst_tupleData,pw]
  · exact (jet_product_zero _ _ _ _ _ _ _).eqTrans (tuple_sum_zero _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  · ipra_step [ih,hi] with [hq,hF] using [subst_jetProduct,subst_jetSum,subst_tupleData,pw]
    refine (jet_product_succ _ _ _ _ _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (tuple_sum_succ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqSymm)
    exact jet_mul_congr _ _ _ _ _ ih (rows.allOpen.wk2.impE hi)

/-- Repeat the row g at each position. -/
def repeatRow (g : PTm 2) : PTm 2 := inst2 g (var 0) (sndT (var 1))

omit [Coefficients] in
theorem repeat_row_at (g : PTm 2) (i v y : PTm n) :
    Γ ⊢[PRAAx] inst2 (repeatRow g) v (pairT i y) ≐ inst2 g v y := by
  ipra_eval [repeatRow,subst_inst2]
  exact congrInst2 g (.eqRefl v) (snd_pair i y)

omit [Coefficients] in
theorem repeat_choice_at (g : PTm 2) (M w y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (choiceBody (repeatRow g)) i (choiceData M w y) ≐ inst2 g (digit M w i) y :=
  (choice_at _ _ _ _ _).eqTrans (repeat_row_at _ _ _ _)

/-- The L-th power of a sum is indexed by ordered L-tuples of summands. -/
theorem jet_power_sum (g : PTm 2) (q F R S N L M y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetSum g q F N M y) L ≐
      jetSum (tupleBody (repeatRow g)) q F N (pw M L) (tupleData q F R S N L M y) := by
  refine (jet_product_constant _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine jet_product_sums _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [_hi] using [subst_jetSum]
  refine jet_sum_congr g (repeatRow g) _ _ _ _ _ _ ?_
  ipra_enter [_hv]
  exact (repeat_row_at _ _ _ _).eqSymm

#print axioms jet_product_sums
#print axioms repeat_row_at
#print axioms repeat_choice_at
#print axioms jet_power_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
