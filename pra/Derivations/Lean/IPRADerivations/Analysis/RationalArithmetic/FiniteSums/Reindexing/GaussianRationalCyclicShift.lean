import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.FiniteSetExponential

/-! Exact finite reindexing by translation on a cyclic grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalCyclicShift

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalPermutationSum
  (mappedBody inst2_mappedBody boundedRange inverseLaw subst_boundedRange subst_inverseLaw permutation_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def data (P a x : PTm n) : PTm n := pairT (pairT P a) x
ipra_subst data

private def index (backward : Bool) (P a i : PTm n) : PTm n :=
  rem ((if backward then monus P a else a)+i) P
@[simp] private theorem subst_index {m : ℕ} (σ : Fin n → PTm m) (b : Bool) (P a i : PTm n) :
    Syn.subst σ (index b P a i) = index b (Syn.subst σ P) (Syn.subst σ a) (Syn.subst σ i) := by
  cases b <;> simp [index, PTm.subst_monus]

private def indexBody (backward : Bool) : PTm 2 :=
  index backward (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

private theorem index_at (backward : Bool) (P a x i : PTm n) : Γ ⊢[PRAAx]
    inst2 (indexBody backward) i (data P a x) ≐ index backward P a i := by
  let d := data P a x
  change Γ ⊢[PRAAx] inst2 (indexBody backward) i d ≐ _
  simp only [inst2, indexBody, subst_index, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have pr : Γ ⊢[PRAAx] fstT (fstT d) ≐ P := by ipra_pair_simp using [d, data]
  have ar : Γ ⊢[PRAAx] sndT (fstT d) ≐ a := by ipra_pair_simp using [d, data]
  ipra_congr (index backward (var 0) (var 1) (var 2) : PTm 3)
    with [pr, ar, .eqRefl i] using [subst_index]

private theorem index_range (backward : Bool) (P a x : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] boundedRange (indexBody backward) P (data P a x) := by
  ipra_enter [_live] with [hP] using [boundedRange, Syn.shift, subst_data]
  ipra_scope i sh Δ
  have hr : Δ ⊢[PRAAx] lt (index backward (sh P) (sh a) i) (sh P) :=
    (div_mod_at (Common.pos_of_one_le hP)).andE₂
  exact lt_congr (index_at backward (sh P) (sh a) (sh x) i).eqSymm (.eqRefl _) hr

private theorem inverse_at (backward : Bool) (P a i : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] le a P) (hi : Γ ⊢[PRAAx] lt i P) :
    Γ ⊢[PRAAx] index (!backward) P a (index backward P a i) ≐ i := by
  let u := if backward then monus P a else a
  let v := if !backward then monus P a else a
  have split : Γ ⊢[PRAAx] v+(u+i) ≐ P*one+i := by
    have h := eq_add_of_le ha
    cases backward <;> simp only [u, v, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true] <;>
      ipra_lc -natEq h
  let pos := Common.pos_of_one_le hP
  have reduce := rem_add_congr pos (.eqRefl (rem v P)) (Division.rem_idempotent (x := u+i) pos)
  have append := (congrAp2 remF split (.eqRefl P)).eqTrans (rem_add_mul pos one i)
  exact reduce.eqTrans (append.eqTrans (rem_of_lt pos hi))

private theorem inverse (backward : Bool) (P a x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le a P) :
    Γ ⊢[PRAAx] inverseLaw (indexBody backward) (indexBody (!backward)) P (data P a x) := by
  ipra_enter [hi] with [hP, ha] using [inverseLaw, Syn.shift, subst_data]
  ipra_scope i sh Δ
  let j := index backward (sh P) (sh a) i
  let d := data (sh P) (sh a) (sh x)
  exact (congrInst2 (indexBody (!backward)) (index_at backward (sh P) (sh a) (sh x) i) (.eqRefl d)).eqTrans
    ((index_at (!backward) (sh P) (sh a) (sh x) j).eqTrans (inverse_at backward (sh P) (sh a) i hP ha hi))

private def unpack (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

private theorem unpack_at (f : PTm 2) (P a x i : PTm n) : Γ ⊢[PRAAx]
    inst2 (unpack f) i (data P a x) ≐ inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, data P a x] (unpack f) ≐ _
  simp only [unpack, subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (.eqRefl i) (snd_pair _ _)

def shiftedBody (f : PTm 2) : PTm 2 := mappedBody (unpack f) (indexBody false)

theorem shifted_at (f : PTm 2) (P a x i : PTm n) : Γ ⊢[PRAAx]
    inst2 (shiftedBody f) i (data P a x) ≐ inst2 f (rem (a+i) P) x := by
  rw [shiftedBody, inst2_mappedBody]
  exact (congrInst2 (unpack f) (index_at false P a x i) (.eqRefl _)).eqTrans (unpack_at f P a x _)

/-- Translating the native residue argument by a fixed offset preserves the full sum. -/
theorem sum_shifted (f : PTm 2) (P a x : PTm n) (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le a P) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (shiftedBody f) P (data P a x) ≐ GaussianRationalFiniteSum.sum f P x := by
  have reindex := permutation_sum (unpack f) (indexBody false) (indexBody true) P (data P a x)
    (index_range false P a x hP) (index_range true P a x hP) (inverse false P a x hP ha) (inverse true P a x hP ha)
  refine reindex.eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded (unpack f) f P (data P a x) x ?_
  ipra_enter [_live] using [Syn.shift, subst_data]
  ipra_scope i sh Δ
  exact unpack_at f (sh P) (sh a) (sh x) i

#print axioms sum_shifted

end LeanProofs.IPRA.Analysis.GaussianRationalCyclicShift
