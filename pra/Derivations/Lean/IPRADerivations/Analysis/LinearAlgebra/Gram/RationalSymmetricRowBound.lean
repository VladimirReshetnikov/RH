import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowBound

/-! # Bounding a symmetric form by its values on standard columns -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open RationalArithmetic (represents)
open RationalColumnHeight (height)
open RationalIntegralBlocks (integerRect)
open RationalNegacyclic (integer_standard)
open RationalStarAlgebraTraceForm (stdCol)

variable {M : PRAModel} {x : M.V} {d X Y H : PTm 1}

/-- A symmetric form given by a row in its second argument is controlled
by its values on pairs of standard columns. -/
theorem symmetric_row_bound (s : PTm 1 → PTm 1 → ZT 1)
    (rep : ∀ V, integerRect V d one ∈ theory M x →
      ∃ R, ∀ W, integerRect W d one ∈ theory M x →
        represents (dot R d W) (s V W) one ∈ theory M x)
    (swap : ∀ V W, integerRect V d one ∈ theory M x → integerRect W d one ∈ theory M x →
      ZT.eq (s V W) (s W V) ∈ theory M x)
    (basis : ∀ j k, lt j d ∈ theory M x → lt k d ∈ theory M x →
      le (zabs (s (stdCol d j) (stdCol d k))) H ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (iy : integerRect Y d one ∈ theory M x) :
    le (zabs (s X Y)) (d * (d * (H * height X d) * height Y d)) ∈ theory M x := by
  obtain ⟨_,rx⟩ := rep X ix
  refine row_bound (s X) rx ?_ iy
  intro j hj
  have ij := ipra_fact [hj] => integer_standard hj
  obtain ⟨_,rj⟩ := rep (stdCol d j) ij
  have h := row_bound (s (stdCol d j)) rj (fun k hk => basis j k hj hk) ix
  ipra_derive [h,e := swap _ _ ij ix]
  exact le_congr (zabs_congr (ZT.toZ_eq e)) (.eqRefl _) h

#print axioms symmetric_row_bound

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
