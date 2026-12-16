import IPRADerivations.Foundations.FilteredTriples

/-! # Recovering a filtered triple from two flattened term indices

The row term already encodes the block and the row. The remainder
of the column term gives the remaining coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Foundations.FilteredTriples

open_ipra
open FiniteSetExponential (pair_lt pair_snd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def term (K side : PTm 2) : PTm 2 := out K * fstT (sndT (var 1)) + side

theorem term_at (K side : PTm 2) (w M B p : PTm n) :
    Γ ⊢[PRAAx] inst2 (term K side) w (data M B p) ≐
      inst2 (out K) w (data M B p)*B + inst2 side w (data M B p) := by
  simp only [term,inst2,PTm.subst_add,PTm.subst_mul,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_one]
  unfold data
  ipra_rw [snd_pair _ _,fst_pair _ _]

variable {K : PTm 2} {w v M B p : PTm n}

theorem term_bounds (hw : Γ ⊢[PRAAx] lt w (count K M B p)) :
    let d := data M B p
    Γ ⊢[PRAAx] lt (inst2 (term K (row K)) w d) (M*B) ⋏
      lt (inst2 (term K (col K)) w d) (M*B) := by
  intro d
  have h := coordinates hw
  exact .andI (lt_congr (term_at _ _ _ _ _ _).eqSymm (.eqRefl _) (pair_lt h.andE₁ h.andE₂.andE₁))
    (lt_congr (term_at _ _ _ _ _ _).eqSymm (.eqRefl _) (pair_lt h.andE₁ h.andE₂.andE₂))

theorem terms_injective (hw : Γ ⊢[PRAAx] lt w (count K M B p))
    (hv : Γ ⊢[PRAAx] lt v (count K M B p))
    (e : Γ ⊢[PRAAx] inst2 (term K (row K)) w (data M B p) ≐ inst2 (term K (row K)) v (data M B p))
    (g : Γ ⊢[PRAAx] inst2 (term K (col K)) w (data M B p) ≐ inst2 (term K (col K)) v (data M B p)) :
    Γ ⊢[PRAAx] w ≐ v := by
  ipra_rw [term_at,term_at] at e
  ipra_rw [term_at,term_at] at g
  have cw := (coordinates hw).andE₂.andE₂
  have cv := (coordinates hv).andE₂.andE₂
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) cw)
  have colEq := (pair_snd pos cw).eqSymm.eqTrans
    ((congrAp2 remF g (.eqRefl B)).eqTrans (pair_snd pos cv))
  have packed := congrAdd (congrMul e (.eqRefl B)) colEq
  exact (recover hw).andE₂.eqSymm.eqTrans
    ((congrAp2 (sumF (BoundedReflection.sgB K)) packed (.eqRefl _)).eqTrans (recover hv).andE₂)

#print axioms term_at
#print axioms term_bounds
#print axioms terms_injective

end LeanProofs.IPRA.Foundations.FilteredTriples
