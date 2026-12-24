import IPRADerivations.Foundations.GeneratedModels.BoxPrefixStep
import IPRADerivations.Core.EvalTactics

/-! # Coding the cutoff as a parameter and accumulating the weight -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V} {n q k i j : PTm 1}

def packedCut (A : PTm 3) : PTm 3 :=
  let z := sndT (var 2)
  eqb (monus (succ (var 0 * fstT (fstT (var 2)) + var 1)) (sndT (fstT (var 2)))) zero *
    inst3 A (var 0) (var 1) z

theorem packedCut_at (A : PTm 3) (q k i j : PTm 1) :
    (inst3 (packedCut A) i j (pairT (pairT q k) (var 0)) ≐ inst3 (cutBox A q k) i j (var 0)) ∈ theory M x := by
  rw [cutBox_at]
  ipra_derive []
  ipra_eval! [packedCut,subst_inst3]

theorem packedCut_total (A : PTm 3) (n q k : PTm 1) :
    (boxSum (packedCut A) n q (pairT (pairT q k) (var 0)) ≐ boxSum (cutBox A q k) n q (var 0)) ∈ theory M x :=
  box_sum_eq fun i j _ _ => packedCut_at A q k i j

theorem cutBox_weight_zero (A : PTm 3) (n q : PTm 1) :
    (boxSum (cutBox A q zero) n q (var 0) ≐ zero) ∈ theory M x := by
  have e := box_sum_eq (M := M) (x := x) (k := n) (q := q) (A := cutBox A q zero)
    (B := scaleBox zero one) (y := var 0) (z := var 0) (by
      intro i j _ _
      have off := cutBox_out A (q := q) (i := i) (j := j) (M := M) (x := x)
        (of_derivation .nil (zero_le _))
      ipra_derive [off,b := scaled_one_at (M := M) (x := x) zero i j]
      exact off.eqTrans b.eqSymm)
  ipra_derive [e,s := box_sum_scaleBox (M := M) (x := x) zero one n q]
  exact e.eqTrans (s.eqTrans (zero_mul _))

theorem cutBox_weight_succ (A : PTm 3) (hk : lt k (n * q) ∈ theory M x) :
    (boxSum (cutBox A q (succ k)) n q (var 0) ≐
      boxSum (cutBox A q k) n q (var 0) + flatEntry A q k) ∈ theory M x := by
  let F := cellBox (quo k q) (rem k q)
  let c := flatEntry A q k
  have sum := box_sum_add (M := M) (x := x) (k := n) (q := q)
    (C := cutBox A q (succ k)) (A := cutBox A q k) (B := scaleBox c F)
    (w := var 0) (y := var 0) (z := var 0) (by
      intro i j _ hj
      rw [← inst3_add]
      exact cutBox_step A k i hj)
  obtain ⟨hi,hj⟩ := mem_and_iff.mp (ipra_fact [hk] => QuotientCoordinates.bounds n q k hk)
  ipra_derive [sum,w := box_sum_cell hi hj,s := box_sum_scaleBox (M := M) (x := x) c F n q]
  exact sum.eqTrans (congrAdd (.eqRefl _)
    (s.eqTrans ((congrMul (.eqRefl _) w).eqTrans (Common.mul_one_right _))))

#print axioms packedCut_at
#print axioms packedCut_total
#print axioms cutBox_weight_zero
#print axioms cutBox_weight_succ

end LeanProofs.IPRA.Foundations.GeneratedModels
