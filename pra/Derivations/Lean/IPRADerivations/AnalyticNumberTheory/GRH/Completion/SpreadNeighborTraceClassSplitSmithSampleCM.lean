import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleProjection

/-! Numerical bounds from the filtered CM grids alone. For each
ordered pair of ranks the grid tests the two trace equations and
the two local integrality bits. The estimates require no inverse
search or previous classification of the sample. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u v : PTm n}

def cmPairs : PTm 3 :=
  let b := fstT (var 2)
  let p := sndT (var 2)
  mapCount (fstT b) (sndT b) p (var 0) p (var 1)

def cmHits : PTm 3 := sg cmPairs

theorem cmPairs_at (s e p k l : PTm n) :
    Γ ⊢[PRAAx] inst3 cmPairs k l (data s e p) ≐ mapCount s e p k p l := by
  ipra_eval [inst3,cmPairs,data,subst_mapCount]

theorem cmHits_at (s e p k l : PTm n) :
    Γ ⊢[PRAAx] inst3 cmHits k l (data s e p) ≐ sg (mapCount s e p k p l) := by
  ipra_eval [inst3,cmHits,cmPairs,data,sg,subst_mapCount]

theorem hit_mono (h : Γ ⊢[PRAAx] le u v) : Γ ⊢[PRAAx] le (sg u) (sg v) := by
  ipra_cases (lt_or_le zero u) as [a,b] with [h]
  · ipra_rw [Common.pos_of_one_le a,Common.pos_of_one_le (le_trans a h),sg_succ,sg_succ] using [sg]
    exact le_refl _
  · ipra_rw [le_antisymm b (zero_le _),sg_zero] using [sg]
    exact zero_le _

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem grid_sum_bound_row {k : PTm n} (hk : Γ ⊢[PRAAx] lt k (sampleSize s e)) :
    Γ ⊢[PRAAx] le (inst2 (oB rawIso) k (pairT (sampleSize s e) (data s e p)))
      (inst2 (oB cmPairs) k (pairT (sampleSize s e) (data s e p))) := by
  ipra_rw [oB_at,oB_at]
  ipra_sum_lin on (sampleSize s e) [hl] with [hp,hk]
    using [subst_sampleSize,subst_prime,subst_data]
  rw [inst2_rowB,inst2_rowB]
  ipra_rw* [fst_pair,snd_pair,rawIso_at,cmPairs_at] using [subst_inst3]
  exact iso_le_map _ _ hp (Common.le_of_lt_succ hk) hp (Common.le_of_lt_succ hl)

theorem grid_sum_bound :
    Γ ⊢[PRAAx] le (pairSum rawIso s e p) (pairSum cmPairs s e p) := by
  unfold pairSum
  apply sum_le_params
  ipra_enter [hk] with [hp] using [subst_sampleSize,subst_prime,subst_data]
  exact grid_sum_bound_row _ _ hp hk

theorem grid_hit_bound_row {k : PTm n} (hk : Γ ⊢[PRAAx] lt k (sampleSize s e)) :
    Γ ⊢[PRAAx] le (inst2 (oB rawHit) k (pairT (sampleSize s e) (data s e p)))
      (inst2 (oB cmHits) k (pairT (sampleSize s e) (data s e p))) := by
  ipra_rw [oB_at,oB_at]
  ipra_sum_lin on (sampleSize s e) [hl] with [hp,hk]
    using [subst_sampleSize,subst_prime,subst_data]
  rw [inst2_rowB,inst2_rowB]
  ipra_rw* [fst_pair,snd_pair,rawHit_at,cmHits_at] using [subst_inst3]
  exact hit_mono (iso_le_map _ _ hp (Common.le_of_lt_succ hk) hp (Common.le_of_lt_succ hl))

theorem grid_hit_bound :
    Γ ⊢[PRAAx] le (pairSum rawHit s e p) (pairSum cmHits s e p) := by
  unfold pairSum
  apply sum_le_params
  ipra_enter [hk] with [hp] using [subst_sampleSize,subst_prime,subst_data]
  exact grid_hit_bound_row _ _ hp hk

theorem grid_mass :
    Γ ⊢[PRAAx] le (sampleSize s e * sampleSize s e * common s e p)
      (mass s e p * pairSum cmPairs s e p) :=
  le_trans (sample_mass s e hp) (mul_le_mul_left _ (grid_sum_bound s e hp))

theorem grid_classes :
    Γ ⊢[PRAAx] le (sampleSize s e * sampleSize s e)
      (classCount s e p * pairSum cmHits s e p) :=
  le_trans (sample_count s e hp) (mul_le_mul_left _ (grid_hit_bound s e hp))

#print axioms cmPairs_at
#print axioms cmHits_at
#print axioms hit_mono
#print axioms grid_sum_bound_row
#print axioms grid_sum_bound
#print axioms grid_hit_bound_row
#print axioms grid_hit_bound
#print axioms grid_mass
#print axioms grid_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
