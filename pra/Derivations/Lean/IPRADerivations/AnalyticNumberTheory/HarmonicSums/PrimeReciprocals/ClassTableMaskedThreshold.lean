import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableSizes
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabelThresholdComparison
import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # Class masks compute label counts below a threshold

On the occupied rows the size program reads the exact row size.
The action on each row reads its class, so the class mask can be
applied before regrouping the count by class. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory sum_eq_model)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (labelColumn label_column_at)
open BinaryDamping (indicator indicator_at)
open ReciprocalThreshold (count_sum hits hit_at)

theorem masked_threshold {M : PRAModel} {x : M.V} (E e d D v t i j : PTm 1) (act : PTm 3) :
    let u := ClassMask.mk E e d D (labelColumn act j) i
    (ReciprocalThreshold.count (indicator (labelColumn (tableLabels E e d D v act) j) i)
      (tableSizes E e d D v) (rowTotal E e d D v v) (var 0) t ≐
      ap2 (sumF (u.test v t)) (rowTotal E e d D v v) (var 0)) ∈ theory M x := by
  intro u
  let a := indicator (labelColumn (tableLabels E e d D v act) j) i
  let s := tableSizes E e d D v
  have rows := sum_eq_model (M := M) (x := x) (rowB (hits a s)) (u.test v t)
    (rowTotal E e d D v v) (pairT t (var 0)) (var 0) (by
      intro r hr
      ipra_derive [hr]
      refine (hit_at a s t r (var 0)).eqTrans ?_
      rw [test_at]
      dsimp only [a,s,u]
      rw [indicator_at,label_column_at,tableLabels_at,label_column_at,tableSizes_at]
      exact congrMul (.eqRefl _) (Common.congrEqb (congrMonus (padded_active hr) (.eqRefl _))
        (.eqRefl _)))
  ipra_derive [rows]
  exact (count_sum a s _ _ _).eqTrans rows

#print axioms masked_threshold

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
