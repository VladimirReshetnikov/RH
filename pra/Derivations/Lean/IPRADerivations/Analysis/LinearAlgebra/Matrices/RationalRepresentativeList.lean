import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScheduledOperator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScheduledProducts

/-! # An explicit list of transported contributions

Each position specifies an input component I, an output class J,
an isometry T and a map B on that component. The column tables
store transposes so that evaluation amounts to right multiplication
by the matrix of weighted values. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalClassSchedule

open_ipra

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalClassMetric (blocks)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq transpose_transpose)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalTensorColumn (transport subst_transport transport_evaluation inject read)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o T B J I : PTm 2}
  {s m c b z y t G V U k : PTm n}

def data (s m c b z y : PTm n) :=
  pairT (pairT s m) (pairT (pairT c b) (pairT z y))

ipra_subst data [subst_pairT]

def atTerm (F : PTm 2) : PTm 2 := inst2 F (var 0) (sndT (sndT (sndT (var 1))))

def matrices (o T B J I : PTm 2) : PTm 2 :=
  let p : PTm 2 := var 1
  let s := fstT (fstT p)
  let m := sndT (fstT p)
  let c := fstT (fstT (sndT p))
  let b := sndT (fstT (sndT p))
  let z := fstT (sndT (sndT p))
  transpose (transport o (atTerm T) (atTerm B) (atTerm J) (atTerm I) s m c b z) (s*m) (c*b)

theorem atTerm_at (F : PTm 2) (t s m c b z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (atTerm F) t (data s m c b z y) ≐ inst2 F t y := by
  ipra_eval! [atTerm,data,subst_inst2]

theorem matrices_at (o T B J I : PTm 2) (t s m c b z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (matrices o T B J I) t (data s m c b z y) ≐
      transpose (transport o (inst2 T t y) (inst2 B t y) (inst2 J t y) (inst2 I t y)
        s m c b z) (s*m) (c*b) := by
  ipra_eval! [matrices,atTerm,data,subst_transpose,subst_transport,subst_inst2,PTm.subst_mul]

theorem recover (o T B J I : PTm 2) (t s m c b z y : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (inst2 (matrices o T B J I) t (data s m c b z y)) (c*b) (s*m))
      (transport o (inst2 T t y) (inst2 B t y) (inst2 J t y) (inst2 I t y) s m c b z) (s*m) (c*b) :=
  matEq_trans (transpose_congr_matEq (matEq_of_eq (matrices_at o T B J I t s m c b z y)))
    (transpose_transpose _ _ _)

theorem entry_evaluation (I B : PTm 2) (c b : PTm n)
    (hj : Γ ⊢[PRAAx] lt (inst2 J t y) s)
    (hq : Γ ⊢[PRAAx] le one (inst2 o (inst2 J t y) z))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G (inst2 T t y) m m) G m m)
    (eq : Γ ⊢[PRAAx] matEq (matMul (read s m (inst2 J t y)) V m (s*m) k)
      (matMul (inst2 T t y) U m m k) m k) :
    Γ ⊢[PRAAx] matEq
      (matMul (inst2 (matrices o T B J I) t (data s m c b z y))
        (matMul (blocks o G s m z) V (s*m) (s*m) k) (c*b) (s*m) k)
      (matMul (inject c b (inst2 I t y))
        (matMul (matMul (transpose (inst2 B t y) m b) G b m m) U b m k) (c*b) b k) (c*b) k :=
  matEq_trans (matMul_congr_left _ _ _ _ (matEq_of_eq (matrices_at o T B J I t s m c b z y)))
    (transport_evaluation _ _ _ _ hj hq iso eq)

#print axioms atTerm_at
#print axioms matrices_at
#print axioms recover
#print axioms entry_evaluation

end LeanProofs.IPRA.Analysis.RationalClassSchedule
