import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Core.CommonLemmas

/-! # Summing a sequence with factored first differences

If the new term is p − uv, its contribution to the weighted
sum of differences is u times −(m−j)v. Keep the previous term
with its remaining multiplicity in the prefix invariant. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalAbelStep

open_ipra


open GaussianRationalHorner (qadd qmul qzero canonical)
open GaussianRationalMetric (qnegative qsub qsub_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right qzero_canonical)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalNaturalScale
  (natScale naturalPoint natScale_as_product natScale_add natScale_congr natScale_one_canonical natScale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem start (w : PTm n) {a p b : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ qzero) (hp : Γ ⊢[PRAAx] p ≐ qzero) (hb : Γ ⊢[PRAAx] b ≐ qzero) :
    Γ ⊢[PRAAx] qadd a (natScale w p) ≐ b :=
  (qadd_congr ha ((natScale_congr (.eqRefl w) hp).eqTrans
    ((natScale_as_product _ _).eqTrans (qmul_zero_right _)))).eqTrans
      ((qadd_zero_right _ qzero_canonical).eqTrans hb.eqSymm)

theorem split (m j d : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (hd : Γ ⊢[PRAAx] canonical d) :
    Γ ⊢[PRAAx] qadd d (natScale (monus m (succ j)) d) ≐ natScale (monus m j) d := by
  have e := (Common.monus_succ_of_lt hj).eqTrans
    (show Γ ⊢[PRAAx] succ (monus m (succ j)) ≐ one + monus m (succ j) by ipra_ring)
  exact ((natScale_congr e (.eqRefl d)).eqTrans ((natScale_add _ _ _).eqTrans
    (qadd_congr (natScale_one_canonical _ hd) (.eqRefl _)))).eqSymm

private theorem distribute (w p u v : PTm n) :
    Γ ⊢[PRAAx] qmul w (qsub p (qmul u v)) ≐
      qadd (qmul w p) (qmul u (qnegative (qmul w v))) := by
  ipra_gauss_eq

theorem advance (m j p u v a b : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (ih : Γ ⊢[PRAAx] qadd a (natScale (monus m j) p) ≐ b) :
    let d := qsub p (qmul u v)
    Γ ⊢[PRAAx] qadd (qadd a d) (natScale (monus m (succ j)) d) ≐
      qadd b (qmul u (qnegative (qmul (naturalPoint (monus m j)) v))) := by
  intro d
  have e := (natScale_as_product (Γ := Γ) (monus m j) d).eqTrans
    ((distribute _ p u v).eqTrans (qadd_congr (natScale_as_product _ _).eqSymm (.eqRefl _)))
  exact (GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
    ((qadd_congr (.eqRefl _) ((split m j d hj (qsub_canonical _ _)).eqTrans e)).eqTrans
      ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqSymm.eqTrans (qadd_congr ih (.eqRefl _))))

theorem finish (m p : PTm n) {a b : PTm n} (ha : Γ ⊢[PRAAx] canonical a)
    (h : Γ ⊢[PRAAx] qadd a (natScale (monus m m) p) ≐ b) :
    Γ ⊢[PRAAx] a ≐ b :=
  (qadd_zero_right _ ha).eqSymm.eqTrans
    ((qadd_congr (.eqRefl _) ((natScale_congr (monus_self m) (.eqRefl p)).eqTrans
      (natScale_zero _)).eqSymm).eqTrans h)

#print axioms start
#print axioms split
#print axioms advance
#print axioms finish

end LeanProofs.IPRA.Analysis.GaussianRationalAbelStep
