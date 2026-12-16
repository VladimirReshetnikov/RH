import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPivotStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPivotIteration
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Unimodular reduction of one integral row in iPRA

At step i the untouched prefix has width m − i. The invariant keeps
the matrix dimensions fixed, including when the prefix is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.Analysis.RationalPivotRow

open_ipra
open LeanProofs.IPRA.Foundations.SignedBezout (g g_positive)
open RationalIntegralBlocks (integerRect subst_integerRect inversePair subst_inversePair
  identity_pair product_pair)
open RationalMatrixAlgebra
open RationalRowBlocks (extend extend_pair)
open RationalRowPrefix (coeff)
open RationalSignedBlock (turn back turn_pair)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W m a i : PTm n}

def correct (W m a i b X Y : PTm n) :=
  le one b ⋏ inversePair X Y (m+one) ⋏
  matEq (matMul (input W m a) X one (m+one) (m+one)) (stage W (monus m i) b i) one (m+one)

def valid (W m a i s : PTm n) := correct W m a i (pivot s) (forward s) (backward s)
def invariant (W m a i : PTm n) := valid W m a i (state W m a i)

ipra_subst correct [subst_inversePair,subst_matEq,subst_matMul,subst_input,subst_stage]
ipra_subst valid [subst_correct,subst_pivot,subst_forward,subst_backward]
ipra_subst invariant [subst_valid,subst_state]

theorem valid_pack {b X Y : PTm n} (h : Γ ⊢[PRAAx] correct W m a i b X Y) :
    Γ ⊢[PRAAx] valid W m a i (pack b X Y) := by
  have e := snd_pair (Γ := Γ) b (pairT X Y)
  unfold valid pivot forward backward pack
  ipra_rw [fst_pair b (pairT X Y),e.fstE,e.sndE] using [subst_correct]
  exact h

theorem base (W m : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] invariant W m a zero := by
  unfold invariant
  ipra_rw [at_zero] using [subst_valid]
  refine valid_pack (.andI ha (.andI (identity_pair _) ?_))
  ipra_rw [monus_zero] using [subst_matEq,subst_stage]
  exact matEq_trans (matMul_id_right _ _ _) (initial W m a)

private theorem resize {X Y d e : PTm n} (h : Γ ⊢[PRAAx] inversePair X Y d)
    (w : Γ ⊢[PRAAx] d ≐ e) : Γ ⊢[PRAAx] inversePair X Y e := by
  ipra_rw [← w] using [subst_inversePair]
  exact h

private theorem resize_step {X Y Z d e : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul X Y one d d) Z one d)
    (w : Γ ⊢[PRAAx] d ≐ e) : Γ ⊢[PRAAx] matEq (matMul X Y one e e) Z one e := by
  ipra_rw [← w] using [subst_matEq,subst_matMul]
  exact h

private theorem resize_stage {X b j t k r : PTm n}
    (h : Γ ⊢[PRAAx] matEq X (stage W j b t) one m)
    (hj : Γ ⊢[PRAAx] j ≐ k) (ht : Γ ⊢[PRAAx] t ≐ r) :
    Γ ⊢[PRAAx] matEq X (stage W k b r) one m := by
  ipra_rw [← hj,← ht] using [subst_matEq,subst_stage]
  exact h

theorem advance (iw : Γ ⊢[PRAAx] integerRect W one m) (hi : Γ ⊢[PRAAx] lt i m)
    (ih : Γ ⊢[PRAAx] invariant W m a i) :
    Γ ⊢[PRAAx] invariant W m a (succ i) := by
  let s := state W m a i
  let j := monus m (succ i)
  have pos : Γ ⊢[PRAAx] le one (pivot s) := ih.andE₁
  have eq : Γ ⊢[PRAAx] matEq (matMul (input W m a) (forward s) one (m+one) (m+one))
      (stage W (monus m i) (pivot s) i) one (m+one) := ih.andE₂.andE₂
  have width : Γ ⊢[PRAAx] j+(one+one)+i ≐ m+one := by
    ipra_lc [j] -natEq (eq_add_of_le hi)
  have skip : Γ ⊢[PRAAx] monus m i ≐ j+one :=
    (Common.monus_succ_of_lt hi).eqTrans (by ipra_ring)
  have succEq : Γ ⊢[PRAAx] i+one ≐ succ i := by ipra_ring
  have pair := extend_pair j i (turn_pair _ (coeff W j) pos)
  have act := step i iw (Common.monus_succ_lt m i hi) pos
  have pair := resize pair width
  have act := resize_stage (resize_step act width) (.eqRefl j) succEq
  have eq := resize_stage eq skip (.eqRefl i)
  unfold invariant
  ipra_rw [at_succ] using [subst_valid]
  refine valid_pack (.andI (g_positive _ _ pos) (.andI (product_pair ih.andE₂.andE₁ pair) ?_))
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ one _ _ eq) act)

theorem finish (iw : Γ ⊢[PRAAx] integerRect W one m) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] invariant W m a m := by
  suffices all : ∀ k : PTm n, (Γ ⊢[PRAAx] le k m) → (Γ ⊢[PRAAx] invariant W m a k) from
    all m (le_refl m)
  intro k hk
  ipra_binduct_upto k using [subst_invariant]
  · exact base W m ha
  · ipra_step [ih,hlt] with [iw,hk] using [subst_integerRect]
    exact advance iw (le_trans hlt hk) ih

theorem reduction (iw : Γ ⊢[PRAAx] integerRect W one m) (ha : Γ ⊢[PRAAx] le one a) :
    let s := state W m a m
    Γ ⊢[PRAAx] inversePair (forward s) (backward s) (m+one) ⋏
      matEq (matMul (input W m a) (forward s) one (m+one) (m+one))
        (output (pivot s) m) one (m+one) := by
  have h := finish iw ha
  have eq := resize_stage h.andE₂.andE₂ (monus_self m) (.eqRefl m)
  exact .andI h.andE₂.andE₁ (matEq_trans eq (final W _ m))

#print axioms reduction

end LeanProofs.IPRA.Analysis.RationalPivotRow
