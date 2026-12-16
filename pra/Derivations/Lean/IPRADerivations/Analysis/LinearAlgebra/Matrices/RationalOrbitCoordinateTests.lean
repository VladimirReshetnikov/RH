import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitAssignment
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentLaws
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentEvaluation

/-! # Supply the tests of the maximizing word from two ambient matrix actions -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests.Assignment

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
open RationalNaturalKernel (geometry subst_geometry)
open RationalNaturalKernel.KernelWitness
  (atPlaceTests widthTests pairings subst_widthTests subst_pairings)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p A B : PTm 2} {q d k M ρ x y j z G f u : PTm n}

def matrices (A B : PTm 2) : Assignment := ⟨table A B, tableScale, Slots.rows (productRows A B)⟩

theorem pair_geometry (t k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (cap : Γ ⊢[PRAAx] le M (pw q d))
    (h : Γ ⊢[PRAAx] invariant p A B G q d u j (space q d z))
    (hx : Γ ⊢[PRAAx] lt x M) (hy : Γ ⊢[PRAAx] lt y M) :
    Γ ⊢[PRAAx] geometry p (table A B) G q d u M j (state q d M (space q d z)) t k x y := by
  have r := relative_at h (lt_of_lt_of_le hx cap) (lt_of_lt_of_le hy cap)
  unfold geometry
  ipra_enter [nx,ny] with [hx,hy,hq,r]
  exact orbit_of_relative t k hq hx hy
    (OrderTactics.one_le_of_ne_zero (.impI (nx.wk.impE Prf.hyp0.eqSymm)))
    (OrderTactics.one_le_of_ne_zero (.impI (ny.wk.impE Prf.hyp0.eqSymm))) r

theorem pairings_at_width (t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k ρ)
    (hd : Γ ⊢[PRAAx] le ρ d)
    (h : Γ ⊢[PRAAx] invariant p A B G q d u j (space q d z))
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) :
    Γ ⊢[PRAAx] (matrices A B).tests.pairings p (table A B) G q d u (pw q ρ) j
      (state q d (pw q ρ) (space q d z)) t k x := by
  have cap := pw_le_pw_exp hq hk
  refine .andI (product_evaluations A B G j z t hq (le_trans hk hd) cap hx) ?_
  ipra_enter [hy] with [hq,cap,hd,h,hx] using [subst_invariant,subst_geometry,subst_state,subst_space]
  exact pair_geometry _ _ hq (pw_le_pw_exp hq hd) h (lt_of_lt_of_le hx cap) (lt_of_lt_of_le hy cap)

theorem at_place (t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le ρ d)
    (h : Γ ⊢[PRAAx] invariant p A B G q d u j (space q d z)) :
    Γ ⊢[PRAAx] (matrices A B).tests.atPlaceTests p (table A B) G q d u (pw q ρ) j
      (state q d (pw q ρ) (space q d z)) t ρ := by
  unfold atPlaceTests widthTests
  ipra_enter [hk,hx] with [hq,hd,h] using [subst_invariant,subst_pairings,subst_state,subst_space]
  exact pairings_at_width _ hq (Order.le_of_lt_succ hk) hd h hx

def matrixLaws (p A B : PTm 2) (G q d f u z : PTm n) :=
  moves p A G q d f u z ⋏ moves p B G q d f u z ⋏
    Fm.all (lt (var 0) (Syn.shift f) ⟶ invariant p A B (Syn.shift G) (Syn.shift q)
      (Syn.shift d) (Syn.shift u) (var 0) (Syn.shift z))

ipra_subst matrixLaws [Syn.shift_subst,Syn.subst_shift]

theorem tests_of_matrices (t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le ρ d)
    (act : Γ ⊢[PRAAx] matrixLaws p A B G q d f u (space q d z))
    (small : Γ ⊢[PRAAx] lt (size (radix (pw q ρ)) f x) f) :
    Γ ⊢[PRAAx] localTests (matrices A B) p G q ρ f d u (state q d (pw q ρ) (space q d z)) t x := by
  have hM := pw_one_le hq ρ
  have v : Γ ⊢[PRAAx] invariant p A B G q d u (firstVacant (radix (pw q ρ)) f x) (space q d z) := by
    ipra_elim act.andE₂.andE₂ at (firstVacant (radix (pw q ρ)) f x) with [(vacant small).andE₁]
      using [subst_invariant]
  exact .andI small (.andI (tableScale_pos _ _ _ _)
    (.andI (table_laws hq hM (pw_le_pw_exp hq hd) act.andE₁ act.andE₂.andE₁)
      (at_place _ hq hd v)))

#print axioms tests_of_matrices

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests.Assignment
