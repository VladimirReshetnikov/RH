import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetGram

/-! A uniform bound on the ordinary Gram entries implies all raw bounds for the singleton. The bound is applied to the remainder and quotient of an arbitrary flattened cell index. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_congr)
open GaussianPositiveRealArithmetic (positive_congr)
open SpreadGramError (sub_congr)
open SpreadPacketAction (sourceOperator)
open SpreadProjectedOrbit (amplitudes principal packet covariance)
open SpreadPacketProjection (rawDifference small)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Ω : Set (Fm PTm n)} {Γ : List (Fm PTm n)}

theorem small_at (S : PTm 3) (M d y k g t a : PTm n)
    (e : Γ ⊢[PRAAx] covariance S zero (sourceOperator stay) M d y (pairT d y) g)
    (hi : Γ ⊢[PRAAx] lt (rem t d) d) (hj : Γ ⊢[PRAAx] lt (quo t d) d)
    (h : Γ ⊢[PRAAx] small a (error S M d y k (rem t d) (quo t d))) :
    Γ ⊢[PRAAx] small a (rawDifference (amplitudes S zero) (principal (sourceOperator stay))
      d k (packet M d y) (pairT d (pairT d y)) g t) := by
  have c := error_at S zero stay M d y k g t e hi hj hi
  exact positive_congr (sub_congr (.eqRefl _) (qmul_congr c (point_congr c)).eqSymm) h

theorem entry_mem (S : PTm 3) (M d y k g t a : PTm n)
    (max : Maximal Consistent Ω) (hd : le one d ∈ Ω) (ht : lt t (d*d) ∈ Ω)
    (e : covariance S zero (sourceOperator stay) M d y (pairT d y) g ∈ Ω)
    (h : ∀ i j : PTm n, lt i d ∈ Ω → lt j d ∈ Ω → small a (error S M d y k i j) ∈ Ω) :
    small a (rawDifference (amplitudes S zero) (principal (sourceOperator stay))
      d k (packet M d y) (pairT d (pairT d y)) g t) ∈ Ω := by
  have use : Uses Ω [le one d,lt t (d*d)] := by simp [Uses,hd,ht]
  have hi : lt (rem t d) d ∈ Ω := close max use (div_mod_at (x := t) (Common.pos_of_one_le Prf.hyp0)).andE₂
  have hj : lt (quo t d) d ∈ Ω := close max use (Division.quo_lt_of_lt_mul (Common.pos_of_one_le Prf.hyp0) Prf.hyp1)
  let Δ := [covariance S zero (sourceOperator stay) M d y (pairT d y) g,
    lt (rem t d) d,lt (quo t d) d,small a (error S M d y k (rem t d) (quo t d))]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,e,hi,hj,h _ _ hi hj])
    (small_at _ _ _ _ _ _ _ _ (get 0) (get 1) (get 2) (get 3))

#print axioms small_at
#print axioms entry_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
