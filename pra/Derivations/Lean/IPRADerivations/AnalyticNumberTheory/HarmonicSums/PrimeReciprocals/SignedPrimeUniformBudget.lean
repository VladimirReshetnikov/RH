import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeUniformIndex
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePooledFees

/-! # Paying for an extra uniform fee in every row of a family

The budget available at an index may depend on that index. It
suffices to check the common extra charge once, before indexing. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)} {s : Scale} {a b H : ZT 1} {R E B : ZB} {v : PTm 1}

theorem total_uniform_combine (s : Scale) (R E : ZB) (m : PTm 1) :
    indexed Γ m ⊢[PRAAx] ZT.eq
      (total s.index (row (uniform (combine R E one) one) one))
      (total s.index (combine (row (uniform R one) one) (row (uniform E one) one) one)) := by
  have sum := at_index m (total_combine (Γ := Γ) s R E one)
  simp only [ZT.subst_eq,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,one,PTm.subst_succ,
    PTm.subst_zero] at sum
  apply ZT.derive
  rw [ZT.toZ_eq (total_uniform_index _ _),ZT.toZ_eq (total_combine _ _ _ _),
    ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq (total_uniform_index _ _),ZT.toZ_eq (total_uniform_index _ _)]
  unfold atIndexZ
  simp only [one,ZT.toZ_eq sum,ZT.toZ_add,ZT.toZ_mul]

theorem balanced_uniform_extra (m q : PTm 1)
    (paid : indexed Γ m ⊢[PRAAx] balancedBudget s.index a (row (uniform R one) one) B v H)
    (fee : Γ ⊢[PRAAx] zle (total s E) (ZT.ofNat (s.c*s.F*q)))
    (room : indexed Γ m ⊢[PRAAx] zle (b+ZT.ofNat (s.index.K*atIndex q)) a) :
    indexed Γ m ⊢[PRAAx] balancedBudget s.index b
      (row (uniform (combine R E one) one) one) B v H := by
  have cost : indexed Γ m ⊢[PRAAx] zle (total s.index (row (uniform E one) one))
      (ZT.ofNat (s.index.c*s.index.F*atIndex q)) := by
    have h := total_uniform_index_le m fee
    simp only [atIndexZ,atIndex,scalarAt,Scale.index,ZT.subst_ofNat,PTm.subst_mul] at h ⊢
    exact h
  have lifted := balanced_add_total (atIndex q) paid cost room
  unfold balancedBudget at lifted ⊢
  refine IntOrder.zle_congr ?_ rfl lifted
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq (total_uniform_combine (Γ := Γ) s R E m)]

#print axioms total_uniform_combine
#print axioms balanced_uniform_extra

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
