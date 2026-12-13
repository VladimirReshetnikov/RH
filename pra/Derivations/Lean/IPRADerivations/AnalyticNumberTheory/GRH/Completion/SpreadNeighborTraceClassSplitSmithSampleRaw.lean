import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleBudget

/-! Pair tests on the original sample, with no quotient search in
their definitions. The sign of the isometry count tests a collision,
while its full value counts the collision with multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l : PTm n}

def rawIso : PTm 3 :=
  let b := fstT (var 2)
  let p := sndT (var 2)
  isoCount (fstT b) (sndT b) p (var 0) p (var 1)

def rawHit : PTm 3 := sg rawIso

def pairSum (g : PTm 3) (s e p : PTm n) :=
  ap2 (sumF (oB g)) (sampleSize s e) (pairT (sampleSize s e) (data s e p))

ipra_subst pairSum [subst_sampleSize,subst_data]

theorem rawIso_at (s e p k l : PTm n) :
    Γ ⊢[PRAAx] inst3 rawIso k l (data s e p) ≐ isoCount s e p k p l := by
  ipra_eval [inst3,rawIso,data,subst_isoCount]

theorem rawHit_at (s e p k l : PTm n) :
    Γ ⊢[PRAAx] inst3 rawHit k l (data s e p) ≐ sg (isoCount s e p k p l) := by
  ipra_eval [inst3,rawHit,rawIso,data,sg,subst_isoCount]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
  (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hl

theorem isometry_cell :
    Γ ⊢[PRAAx] inst2 (colB rawIso) k (pairT l (data s e p)) ≐
      inst2 orderTable (classIndex s e p l) (data s e p) * eqb (classIndex s e p k) (classIndex s e p l) := by
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair,rawIso_at,order_at] using [subst_inst3]
  have a := class_complete s e hp hl
  have d := same_order s e hp (class_kept s e a.andE₁).andE₁ hp hl a.andE₂
  have b := rankMate_of_related s e hp hp hk hk (related_self s e hp hk)
  refine (isoCount_formula s e hp hk hp hl).eqTrans ?_
  ipra_rw [b]
  exact (mul_comm _ _).eqTrans (congrMul d.eqSymm (.eqRefl _))

theorem collision_cell :
    Γ ⊢[PRAAx] inst2 (colB rawHit) k (pairT l (data s e p)) ≐
      eqb (classIndex s e p k) (classIndex s e p l) := by
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair,rawHit_at] using [subst_inst3]
  have a := class_criterion s e hp hk hl
  ipra_cases (lt_or_le zero (isoCount s e p k p l)) as [h,z] with [a]
  · ipra_rw [Common.pos_of_one_le h,sg_succ,eqb_of_eq (a.andE₁.impE h)] using [sg]
  · have b : le (isoCount s e p k p l) zero :: Γ ⊢[PRAAx]
        neg (classIndex s e p k ≐ classIndex s e p l) :=
      .impI (lt_irrefl zero _ (le_trans (a.andE₂.wk.impE Prf.hyp0) z.wk))
    ipra_rw [le_antisymm z (zero_le _),sg_zero,eqb_of_ne b] using [sg]

#print axioms rawIso_at
#print axioms rawHit_at
#print axioms isometry_cell
#print axioms collision_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
