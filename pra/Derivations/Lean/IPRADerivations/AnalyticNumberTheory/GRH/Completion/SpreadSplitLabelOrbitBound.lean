import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelOrbit

/-! Count the image of the unit exponents. Distinct inputs
give distinct addresses below the product of the image size
and the number of conjugates. No divisibility or lower bound
on the image size is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

def capacity (F : PTm 2) (p m N x : PTm n) := offset F m x (pw p N)*N
ipra_subst capacity

def key (F : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let m := fstT (sndT (var 1))
  let N := fstT (sndT (sndT (var 1)))
  let x := sndT (sndT (sndT (var 1)))
  rem (address F p m N x (var 0)) (capacity F p m N x)

def args (p m N x : PTm n) := pairT p (pairT m (pairT N x))
ipra_subst args

theorem key_at (F : PTm 2) (p m N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (key F) i (args p m N x) ≐ rem (address F p m N x i) (capacity F p m N x) := by
  unfold args
  ipra_eval [key,subst_address,subst_capacity]

private theorem bounded (F : PTm 2) (p m N x : PTm n)
    (pos : Γ ⊢[PRAAx] le one (capacity F p m N x)) :
    Γ ⊢[PRAAx] Permutation.rangeAll (key F) (capacity F p m N x) (args p m N x) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [pos] using [subst_capacity,subst_args]
  exact lt_congr (key_at _ _ _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le pos)).andE₂

theorem left_inverse (F : PTm 2) (p m N x i : PTm n)
    (h : Γ ⊢[PRAAx] covers F p m N x) (hi : Γ ⊢[PRAAx] lt i (phi m)) :
    Γ ⊢[PRAAx] recover F p m N x (inst2 (key F) i (args p m N x)) ≐ i := by
  ipra_obtain ⟨small,e⟩ := decode F p m N x i h hi
  have k := (key_at F p m N x i).eqTrans (Division.div_mod_of_lt (Foundations.MixedRadix.pos_of_lt small) small).andE₂
  ipra_rw [k] using [subst_recover]
  exact e

theorem image_bound (F : PTm 2) (p m N x : PTm n)
    (h : Γ ⊢[PRAAx] covers F p m N x) :
    Γ ⊢[PRAAx] le (phi m) (N*size (image F) (pw p N) (source m x)) := by
  refine le_congr (.eqRefl _) (mul_comm _ _) ?_
  ipra_cases (lt_or_le (capacity F p m N x) (phi m)) as [big,small] with [h]
  · have hz := (decode F p m N x zero h (lt_of_le_of_lt (zero_le _) big)).andE₁
    ipra_obtain ⟨hi,hj,e⟩ := Pigeonhole.pigeonhole
      (bounded F p m N x (lt_of_le_of_lt (zero_le _) hz))
    have j := lt_of_le_of_lt hj big
    have i := lt_of_lt_of_le hi (le_of_lt j)
    have a := left_inverse F p m N x _ h i
    ipra_rw [e] at a using [subst_recover]
    have ij := a.eqSymm.eqTrans (left_inverse F p m N x _ h j)
    exact lt_irrefl _ _ (lt_congr ij (.eqRefl _) hi)
  · exact small

#print axioms left_inverse
#print axioms image_bound

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
