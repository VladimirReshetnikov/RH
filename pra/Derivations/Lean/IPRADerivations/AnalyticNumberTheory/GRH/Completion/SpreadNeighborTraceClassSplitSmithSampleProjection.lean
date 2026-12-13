import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleRaw

/-! Forgetting the inverse witness is injective. This bounds
the isometry count by the filtered count of CM pairs with only
the two pullback equations and the local integrality tests. -/

set_option autoImplicit false
set_option maxHeartbeats 135000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadCodedMatrixAlgebra (same_refl)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborSplitChart (halfRank)
open SpreadResidueInjection (count_lower)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l i : PTm n}

def projection (s e p k q l i : PTm n) :=
  quo (isoWord s e p k q l i) (mapCount s e q l p k)

ipra_subst projection [quo,subst_isoWord,subst_mapCount]

def projectF : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  projection (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

def projectTest : PTm 2 :=
  monus one (eqb (inst2 projectF (var 0) (sndT (var 1))) (fstT (var 1)))

def projectG : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  Search.mu projectTest (isoCount (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c))
    (pairT (var 0) (var 1))

theorem projectF_at (s e p k q l i : PTm n) :
    Γ ⊢[PRAAx] inst2 projectF i (reverseArgs s e p k q l) ≐ projection s e p k q l i := by
  ipra_eval [projectF,reverseArgs,subst_projection]

theorem projectG_at (s e p k q l j : PTm n) :
    Γ ⊢[PRAAx] inst2 projectG j (reverseArgs s e p k q l) ≐
      Search.mu projectTest (isoCount s e p k q l) (pairT j (reverseArgs s e p k q l)) := by
  ipra_eval [projectG,reverseArgs,Search.mu,subst_isoCount]

theorem project_test (s e p k q l i j : PTm n) :
    Γ ⊢[PRAAx] inst2 projectTest i (pairT j (reverseArgs s e p k q l)) ≐
      monus one (eqb (projection s e p k q l i) j) := by
  ipra_eval [projectTest,projectF,reverseArgs,subst_projection,subst_eqb]

private theorem projection_same {X Y : PTm n} (N : PTm n)
    (h : Γ ⊢[PRAAx] X ≐ Y) : Γ ⊢[PRAAx] same X Y N N := by
  ipra_rw [h] using [subst_same]
  exact same_refl _ _ _

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem project_cancel (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) :
    Γ ⊢[PRAAx] inst2 projectG (projection s e p k q l i) (reverseArgs s e p k q l) ≐ i := by
  have u := (project_test (Γ := Γ) s e p k q l i (projection s e p k q l i)).eqTrans
    ((congrMonus (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (monus_self _))
  have b := Search.search_found (f := projectTest) u hi
  have d := Common.eq_of_eqb_compl_zero ((project_test _ _ _ _ _ _ _ _).eqSymm.eqTrans b.andE₂.andE₁)
  refine (projectG_at _ _ _ _ _ _ _).eqTrans (iso_unique s e hp hk hq hl b.andE₁ hi ?_)
  exact projection_same _ (index_congr s e p k q l d)

theorem iso_le_map : Γ ⊢[PRAAx] le (isoCount s e p k q l) (mapCount s e p k q l) := by
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (count_lower projectF projectG one _ _ (reverseArgs s e p k q l) zero one ?_)
  ipra_enter [hi] with [hp,hk,hq,hl] using [subst_prime,subst_halfRank,subst_reverseArgs,
    subst_isoCount,subst_mapCount]
  have t := (coordinates _ _ hi).andE₁
  refine .andI (lt_congr (projectF_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) t)
    (.andI ?_ (by simp [inst2]; exact le_refl _))
  exact (congrInst2 projectG (projectF_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (project_cancel _ _ hp hk hq hl hi)

#print axioms projectF_at
#print axioms projectG_at
#print axioms project_test
#print axioms project_cancel
#print axioms iso_le_map

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
