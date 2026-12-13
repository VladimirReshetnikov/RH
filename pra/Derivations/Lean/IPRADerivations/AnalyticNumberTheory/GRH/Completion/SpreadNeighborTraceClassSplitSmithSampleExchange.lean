import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleBudget

/-! Exchange the second copy of each fiber with the original rank
sample. This turns the quadratic sum over classes into a sum over
ranks with one factor of the fiber size. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis.WeightedCauchySchwarz (inst2_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadMassFibers (count column_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k : PTm n}

def momentTable (a : PTm 2) : PTm 3 :=
  eqb (inst2 rankTag (var 1) (var 2)) (var 0) * inst2 (a*sizes) (var 0) (var 2)

theorem moment_at (a : PTm 2) (i k x : PTm n) :
    inst3 (momentTable a) i k x =
      eqb (inst2 rankTag k x) i * inst2 (a*sizes) i x := by
  change Syn.subst ![i,k,x] (momentTable a) = _
  simp only [momentTable,subst_eqb,PTm.subst_mul,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem moment_row (a : PTm 2) (s e p i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (momentTable a)) i (pairT (sampleSize s e) (data s e p)) ≐
      inst2 (a*(sizes*sizes)) i (data s e p) := by
  refine (oB_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans (t := frequency s e p i * inst2 (a*sizes) i (data s e p)) ?_ ?_
  · unfold frequency count
    ipra_sum_lin on (sampleSize s e) [_hk] using [subst_sampleSize,subst_data,subst_inst2]
    rw [inst2_rowB,moment_at]
    ipra_rw [fst_pair,snd_pair,column_at] using [subst_inst2]
  · rw [inst2_mul,inst2_mul,inst2_mul]
    ipra_rw* [sizes_at]
    ipra_ring

theorem moment_col (a : PTm 2) (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] lt k (sampleSize s e)) :
    Γ ⊢[PRAAx] inst2 (pB (momentTable a)) k (pairT (classCount s e p) (data s e p)) ≐
      inst2 (a*sizes) (classIndex s e p k) (data s e p) := by
  have h := (class_complete s e hp (Common.le_of_lt_succ hk)).andE₁
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (sum_delta (a*sizes) h))
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_classCount,subst_data,subst_classIndex]
  rw [inst2_colB,moment_at,inst2_dB]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,rankTag_at] using [subst_inst2]

theorem square_exchange (a : PTm 2) (s e p : PTm n) :
    Γ ⊢[PRAAx] squareTotal a s e p ≐
      ap2 (sumF (pB (momentTable a))) (sampleSize s e) (pairT (classCount s e p) (data s e p)) := by
  refine .eqTrans ?_ (fubini _ _ _ _)
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_sampleSize,subst_classCount,subst_data]
  exact (moment_row a _ _ _ _).eqSymm

#print axioms moment_at
#print axioms moment_row
#print axioms moment_col
#print axioms square_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
