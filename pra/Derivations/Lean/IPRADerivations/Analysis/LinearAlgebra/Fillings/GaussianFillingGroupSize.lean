import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergyProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers

/-! # Total degree of the grouped filling bound

A group has degree equal to the sum of the heights of its assigned
columns. Summing over the groups counts each box exactly once. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.PairedSum (fstB inst2_fstB)
open GaussianFillingOccupancy (assigned subst_assigned assigned_at groupHeight_at fullHeight fullHeight_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A W d M y : PTm n} {g : PTm 2}

theorem assigned_covers (a : Γ ⊢[PRAAx] assigned g d M y A W) :
    Γ ⊢[PRAAx] covers g d M y := by
  unfold covers
  ipra_enter [hk] with [a] using [subst_assigned]
  exact (assigned_at a hk).andE₁

theorem groupSize_mass (g : PTm 2) (D d y j : PTm n) :
    Γ ⊢[PRAAx] groupSize g D d y j ≐ Fibers.mass g fullHeight d j y D := by
  apply sum_congr_bounded
  ipra_enter [_hk]
  refine (groupHeight_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (Fibers.cell_at _ _ _ _ _ _).eqSymm)
  rw [fullHeight_at]
  exact .eqRefl _

theorem groupSizes_sum_of_covers (D N : PTm n) (h : Γ ⊢[PRAAx] covers g d M y) :
    Γ ⊢[PRAAx] ap2 (sumF (groupSizes g)) M (groupParameters D d N y) ≐ heightSum D d := by
  refine Prf.eqTrans ?_ (Fibers.partition g fullHeight d M y D h)
  apply sum_congr_bounded
  ipra_enter [_hj] using [subst_groupParameters]
  exact ipra_chain [groupSizes_at _ _ _ _ _ _,groupSize_mass _ _ _ _ _,← Fibers.body_at _ _ _ _ _ _]

theorem groupSizes_sum (D N : PTm n) (a : Γ ⊢[PRAAx] assigned g d M y A W) :
    Γ ⊢[PRAAx] ap2 (sumF (groupSizes g)) M (groupParameters D d N y) ≐ heightSum D d :=
  groupSizes_sum_of_covers D N (assigned_covers a)

/-- Degree in the paired parameter used by `energyWeights`. -/
theorem energy_degree (D N z : PTm n) (a : Γ ⊢[PRAAx] assigned g d M y A W) :
    Γ ⊢[PRAAx] ap2 (sumF (fstB (groupSizes g))) M (pairT (groupParameters D d N y) z) ≐
      heightSum D d := by
  refine Prf.eqTrans ?_ (groupSizes_sum D N a)
  apply sum_congr_bounded
  ipra_enter [_hj]
  rw [inst2_fstB]
  exact congrInst2 _ (.eqRefl _) (fst_pair _ _)

#print axioms assigned_covers
#print axioms groupSize_mass
#print axioms groupSizes_sum_of_covers
#print axioms groupSizes_sum
#print axioms energy_degree

end LeanProofs.IPRA.Analysis.GaussianFillingAction
