import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingColumns

/-! The product of the actual lifted determinants in the filling's
original column order. One step multiplies by the sparse vector of
the next polynomial minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fillingData (p F S H J A b : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT J b) A)
ipra_subst fillingData

def fillingBody : PTm 2 :=
  let q := fstT (fstT (var 1))
  let z := sndT (fstT (var 1))
  let r := fstT (sndT (var 1))
  fillingDet (fstT q) (sndT q) (fstT z) (sndT z) (fstT r) (sndT r)
    (entry (sndT (sndT (var 1))) (var 0))

theorem filling_body_at (p F S H J A b i : PTm n) :
    Γ ⊢[PRAAx] inst2 fillingBody i (fillingData p F S H J A b) ≐
      fillingDet p F S H J b (entry A i) := by
  ipra_eval [fillingBody,fillingData,subst_fillingDet,subst_entry]

def fillingProduct (p F S H J A b d : PTm n) :=
  liftedProduct fillingBody p F S H d (fillingData p F S H J A b)
ipra_subst fillingProduct [subst_liftedProduct,subst_fillingData]

theorem filling_product_zero (p F S H J A b : PTm n) :
    Γ ⊢[PRAAx] fillingProduct p F S H J A b zero ≐ unit (liftPacket p F S H) :=
  product_fold_zero fillingBody _ _ _ _ _

theorem filling_product_succ (p F S H J A b i : PTm n) :
    Γ ⊢[PRAAx] fillingProduct p F S H J A b (succ i) ≐
      liftMul p F S H (fillingProduct p F S H J A b i) (fillingDet p F S H J b (entry A i)) :=
  (product_fold_succ fillingBody _ _ _ _ i _).eqTrans
    (product_congr _ _ _ (.eqRefl _) (filling_body_at p F S H J A b i))

theorem filling_product_step (p F S H J A T d N i Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A d d) T) (hi : Γ ⊢[PRAAx] lt i d)
    (prefixEq : Γ ⊢[PRAAx] fillingProduct p F S H J A (succ T) i ≐ Z) :
    let b := succ T
    let c := entry A i
    Γ ⊢[PRAAx] fillingProduct p F S H J A b (succ i) ≐
      liftMul p F S H Z (polynomialVector (pw p (succ H)) F (pw p J) (columnMinor c b) (columnDegree c b)) :=
  (filling_product_succ p F S H J A _ i).eqTrans (product_congr _ _ _ prefixEq
    (filling_column_vector p F S H J A T d N i hp hF labels radix hi))

#print axioms filling_body_at
#print axioms filling_product_zero
#print axioms filling_product_succ
#print axioms filling_product_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
