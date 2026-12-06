import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Foundations.DemandClosure
import IPRADerivations.Foundations.ChainViability
import IPRADerivations.Foundations.SequenceComposition

/-!
# A concrete cyclic two-coordinate demand closure

The actual operator is (min B (y+1), min C (x+1)). Its cap preservation
and monotonicity are derived from arithmetic, not provided as contracts.
The checked finite-demand orbit therefore stabilizes after B+C steps and
is the least capped prefixed point. Both caps, including zero, are runtime
data. This is a cyclic precision-demand instance, not certificate execution.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.TwoCoordinateDemandClosure

open_ipra exports
open LeanProofs.IPRA.Foundations.DemandClosure
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def two : PTm n := succ one
def clip (B x : PTm n) : PTm n := monus B (monus B x)
def value (a b i : PTm n) : PTm n := a*monus one i+b*monus one (monus one i)
def vectorBody : PTm 2 := value (fstT (var 1)) (sndT (var 1)) (var 0)
def vector (a b : PTm n) : PTm n := sequence vectorBody two (pairT a b)
def update (B C v : PTm n) : PTm n := vector
  (clip B (succ (entry v one))) (clip C (succ (entry v zero)))
def operator : PTm 2 := update (fstT (var 1)) (sndT (var 1)) (var 0)

@[simp] theorem subst_two {m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (two : PTm n) = two := by simp [two]
ipra_subst clip
ipra_subst value
ipra_subst vector
ipra_subst update

theorem clip_le (B x : PTm n) : Γ ⊢[PRAAx] le (clip B x) B := ChainViability.monus_le _ _
theorem clip_of_above (B x : PTm n) (h : Γ ⊢[PRAAx] le B x) : Γ ⊢[PRAAx] clip B x ≐ B :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)
theorem clip_of_below (B x : PTm n) (h : Γ ⊢[PRAAx] le x B) : Γ ⊢[PRAAx] clip B x ≐ x := by
  have e := (eq_add_of_le h).eqTrans (add_comm _ _)
  exact (congrMonus e (.eqRefl _)).eqTrans (add_monus' _ _)
theorem clip_mono (B x y : PTm n) (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] le (clip B x) (clip B y) := by
  refine .orE (le_total B y) ?_ ?_
  · exact le_congr (.eqRefl _) (clip_of_above B y Prf.hyp0).eqSymm (clip_le B x)
  · exact le_congr (clip_of_below B x (le_trans h.wk Prf.hyp0)).eqSymm
      (clip_of_below B y Prf.hyp0).eqSymm h.wk

theorem vector_congr {a b c d : PTm n} (h : Γ ⊢[PRAAx] a ≐ c) (k : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] vector a b ≐ vector c d := by
  ipra_congr (vector (var 0) (var 1)) with [h, k] using [subst_vector]
theorem update_congr {B C v B' C' v' : PTm n}
    (hB : Γ ⊢[PRAAx] B ≐ B') (hC : Γ ⊢[PRAAx] C ≐ C') (hv : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] update B C v ≐ update B' C' v' := by
  ipra_congr (update (var 0) (var 1) (var 2)) with [hB, hC, hv] using [subst_update]
theorem value_at (a b i : PTm n) : Γ ⊢[PRAAx] inst2 vectorBody i (pairT a b) ≐ value a b i := by
  simp only [vectorBody,inst2,subst_value,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAdd (congrMul (fst_pair _ _) (.eqRefl _)) (congrMul (snd_pair _ _) (.eqRefl _))
theorem vector_lookup (a b i : PTm n) (hi : Γ ⊢[PRAAx] lt i two) :
    Γ ⊢[PRAAx] entry (vector a b) i ≐ value a b i :=
  (MasterCertificate.sequence_decode vectorBody hi).eqTrans (value_at a b i)
theorem vector_zero (a b : PTm n) : Γ ⊢[PRAAx] entry (vector a b) zero ≐ a := by
  refine (vector_lookup a b zero (zero_lt_succ one)).eqTrans ?_
  exact (congrAdd (congrMul (.eqRefl _) (monus_zero one))
    (congrMul (.eqRefl _) ((congrMonus (.eqRefl _) (monus_zero one)).eqTrans (monus_self one)))).eqTrans
      (by ipra_ring)
theorem vector_one (a b : PTm n) : Γ ⊢[PRAAx] entry (vector a b) one ≐ b := by
  refine (vector_lookup a b one (le_refl two)).eqTrans ?_
  exact (congrAdd (congrMul (.eqRefl _) (monus_self one))
    (congrMul (.eqRefl _) ((congrMonus (.eqRefl _) (monus_self one)).eqTrans (monus_zero one)))).eqTrans
      (by ipra_ring)
theorem vector_length (a b : PTm n) : Γ ⊢[PRAAx] length (vector a b) ≐ two :=
  MasterCertificate.sequence_length _ _ _
theorem ordered_vector {a b c d : PTm n} (ha : Γ ⊢[PRAAx] le a c) (hb : Γ ⊢[PRAAx] le b d) :
    Γ ⊢[PRAAx] ordered two (vector a b) (vector c d) := by
  apply ordered_intro
  ipra_enter [hi] with [ha, hb] using [subst_vector, subst_two]
  exact le_congr (vector_lookup _ _ (var 0) hi).eqSymm (vector_lookup _ _ (var 0) hi).eqSymm
    (add_le_add₂ (mul_le_mul_right _ ha) (mul_le_mul_right _ hb))
theorem operator_at (B C v : PTm n) : Γ ⊢[PRAAx] inst2 operator v (pairT B C) ≐ update B C v := by
  simp only [operator,inst2,subst_update,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact update_congr (fst_pair _ _) (snd_pair _ _) (.eqRefl _)
theorem update_bounded (B C v : PTm n) : Γ ⊢[PRAAx] ordered two (update B C v) (vector B C) :=
  ordered_vector (clip_le _ _) (clip_le _ _)
alias succ_mono := Common.succ_le_succ
theorem update_mono (B C v w : PTm n) (h : Γ ⊢[PRAAx] ordered two v w) :
    Γ ⊢[PRAAx] ordered two (update B C v) (update B C w) :=
  ordered_vector (clip_mono _ _ _ (succ_mono (ordered_at h (le_refl two))))
    (clip_mono _ _ _ (succ_mono (ordered_at h (zero_lt_succ one))))
private theorem ordered_congr {r r' a a' b b' : PTm n}
    (hr : Γ ⊢[PRAAx] r ≐ r') (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (h : Γ ⊢[PRAAx] ordered r a b) : Γ ⊢[PRAAx] ordered r' a' b' := by
  ipra_eqSubsts (ordered (var 0) (var 1) (var 2) : Fm PTm 3) with [hr, ha, hb] from h

theorem maps (B C : PTm n) : Γ ⊢[PRAAx] mapsInto operator two (vector B C) (pairT B C) := by
  unfold mapsInto
  ipra_enter [_hv]
  exact ordered_congr (.eqRefl _) (operator_at _ _ (var 0)).eqSymm (.eqRefl _) (update_bounded _ _ (var 0))
theorem monotone (B C : PTm n) : Γ ⊢[PRAAx] monotoneOn operator two (vector B C) (pairT B C) := by
  unfold monotoneOn
  ipra_enter [_hv, _hw, hle]
  exact ordered_congr (.eqRefl _) (operator_at _ _ (var 1)).eqSymm (operator_at _ _ (var 0)).eqSymm
    (update_mono _ _ _ _ hle)

theorem rank_vector (B C : PTm n) : Γ ⊢[PRAAx] rank two (vector B C) ≐ B+C := by
  have e1 := sum_succ' (Γ := Γ) coordinateBody one (vector B C)
  have e0 := sum_succ' (Γ := Γ) coordinateBody zero (vector B C)
  rw [coordinateBody_at] at e1 e0
  ipra_lc [rank, two] natEq e1 + natEq e0 + natEq (sum_zero (Γ := Γ) coordinateBody (vector B C)) +
    natEq (vector_zero (Γ := Γ) B C) + natEq (vector_one (Γ := Γ) B C)

theorem actual_cyclic_closure (B C : PTm n) : Γ ⊢[PRAAx]
    closureConclusion operator two (vector B C) (pairT B C) := demand_closure (maps B C) (monotone B C)

def orbit (B C k : PTm n) : PTm n := iterate operator k two (pairT B C)
def result (B C : PTm n) : PTm n := orbit B C (B+C)
def resultF : PR 2 := PTm.toPR (result (var 0) (var 1))
def run (B C : PTm n) : PTm n := ap2 resultF B C
ipra_subst orbit
ipra_subst result
ipra_subst run

theorem rank_stage (B C : PTm n) : Γ ⊢[PRAAx]
    iterate operator (rank two (vector B C)) two (pairT B C) ≐ result B C :=
  congrAp2 _ (rank_vector B C) (.eqRefl _)
theorem rank_next_stage (B C : PTm n) : Γ ⊢[PRAAx]
    iterate operator (succ (rank two (vector B C))) two (pairT B C) ≐ orbit B C (succ (B+C)) :=
  congrAp2 _ (congrSucc (rank_vector B C)) (.eqRefl _)
theorem result_bounded (B C : PTm n) : Γ ⊢[PRAAx] ordered two (result B C) (vector B C) :=
  iterate_bounded_at (maps B C) (B+C)
theorem result_prefixed (B C : PTm n) : Γ ⊢[PRAAx] prefixed operator two (result B C) (pairT B C) :=
  ordered_congr (.eqRefl _) (congrInst2 operator (rank_stage B C) (.eqRefl _))
    (rank_stage B C) (closure_prefixed (maps B C) (monotone B C))
theorem result_stable_at (B C i : PTm n) (hi : Γ ⊢[PRAAx] lt i two) : Γ ⊢[PRAAx]
    entry (result B C) i ≐ entry (orbit B C (succ (B+C))) i := by
  have h : Γ ⊢[PRAAx] entry (iterate operator (rank two (vector B C)) two (pairT B C)) i ≐
      entry (iterate operator (succ (rank two (vector B C))) two (pairT B C)) i := by
    ipra_elim (closure_stable (Γ := Γ) (maps B C) (monotone B C)) at i with [hi]
  exact (entry_congr (rank_stage B C).eqSymm (.eqRefl _)).eqTrans
    (h.eqTrans (entry_congr (rank_next_stage B C) (.eqRefl _)))
theorem result_least (B C e : PTm n) (he : Γ ⊢[PRAAx] ordered two e (vector B C))
    (hp : Γ ⊢[PRAAx] prefixed operator two e (pairT B C)) : Γ ⊢[PRAAx] ordered two (result B C) e :=
  iterate_le_prefixed_at (maps B C) (monotone B C) he hp (B+C)
theorem result_program (B C : PTm n) : Γ ⊢[PRAAx] run B C ≐ result B C := by
  simpa [run, resultF, ap2] using toPR_eq (Γ := Γ) (result (var 0) (var 1) : PTm 2) ![B, C]
theorem returned_bounded (B C : PTm n) : Γ ⊢[PRAAx] ordered two (run B C) (vector B C) :=
  ordered_congr (.eqRefl _) (result_program B C).eqSymm (.eqRefl _) (result_bounded B C)
theorem returned_prefixed (B C : PTm n) : Γ ⊢[PRAAx] prefixed operator two (run B C) (pairT B C) :=
  ordered_congr (.eqRefl _) (congrInst2 operator (result_program B C).eqSymm (.eqRefl _))
    (result_program B C).eqSymm (result_prefixed B C)
theorem returned_stable_at (B C i : PTm n) (hi : Γ ⊢[PRAAx] lt i two) : Γ ⊢[PRAAx]
    entry (run B C) i ≐ entry (orbit B C (succ (B+C))) i :=
  (entry_congr (result_program B C) (.eqRefl _)).eqTrans (result_stable_at B C i hi)
theorem returned_least (B C e : PTm n) (he : Γ ⊢[PRAAx] ordered two e (vector B C))
    (hp : Γ ⊢[PRAAx] prefixed operator two e (pairT B C)) : Γ ⊢[PRAAx] ordered two (run B C) e :=
  ordered_congr (.eqRefl _) (result_program B C).eqSymm (.eqRefl _) (result_least B C e he hp)

theorem actual_cap_sum_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (rank two (vector (var 0) (var 1)) ≐ var 0+var 1) := closeUniv 2 (rank_vector _ _)
theorem actual_operator_contracts_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (mapsInto operator two (vector (var 0) (var 1)) (pairT (var 0) (var 1)) ⋏
      monotoneOn operator two (vector (var 0) (var 1)) (pairT (var 0) (var 1))) :=
  closeUniv 2 (.andI (maps _ _) (monotone _ _))
theorem actual_cyclic_closure_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (closureConclusion operator two (vector (var 0) (var 1)) (pairT (var 0) (var 1))) :=
  closeUniv 2 (actual_cyclic_closure _ _)
theorem actual_result_bounded_prefixed_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (ordered two (run (var 0) (var 1)) (vector (var 0) (var 1)) ⋏
      prefixed operator two (run (var 0) (var 1)) (pairT (var 0) (var 1))) :=
  closeUniv 2 (.andI (returned_bounded _ _) (returned_prefixed _ _))
theorem actual_sum_budget_stability_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (lt (var 2) two ⟶ entry (run (var 0) (var 1)) (var 2) ≐
      entry (orbit (var 0) (var 1) (succ (var 0+var 1))) (var 2)) :=
  closeUniv 3 (.impI (returned_stable_at _ _ _ Prf.hyp0))
theorem actual_least_prefixed_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (ordered two (var 2) (vector (var 0) (var 1)) ⟶
      prefixed operator two (var 2) (pairT (var 0) (var 1)) ⟶ ordered two (run (var 0) (var 1)) (var 2)) :=
  closeUniv 3 (.impI (.impI (returned_least _ _ _ Prf.hyp1 Prf.hyp0)))
theorem actual_result_program_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (run (var 0) (var 1) ≐ orbit (var 0) (var 1) (var 0+var 1)) := closeUniv 2 (result_program _ _)

end LeanProofs.IPRA.Foundations.TwoCoordinateDemandClosure
