import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionLaws

/-! Construct the exact ambient action on a packet family from class arithmetic alone. The inverse class translation is computed by dividing the identity label by the current translate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)
open SpreadTranslatedUnitary (permutes subst_carries action subst_step)
open SpreadGreedyStack (target subst_target)
open TerminalLatticeSample (packetProgram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem return_at (r p q : PTm 2) (G C g y c : PTm n)
    (e : Γ ⊢[PRAAx] laws r p q G C y) (hg : Γ ⊢[PRAAx] lt g G)
    (hc : Γ ⊢[PRAAx] lt c C) :
    let x := pairT g y
    Γ ⊢[PRAAx] lt (inst2 (inverse r p) c x) C ⋏ inst2 r (inst2 (inverse r p) c x) x ≐ c := by
  dsimp only
  let w := inst2 p zero (pairT g y)
  have hw : Γ ⊢[PRAAx] lt w G := (bounded_left_inverse_at _ _ _ _ zero
    (law_at _ _ _ _ _ _ _ e hg).andE₁ (le_trans (Common.one_le_succ _) hg)).andE₁
  have a := left r p q G C g y e hg
  have b := left r p q G C w y e hw
  have v := bounded_left_inverse_at _ _ _ _ _ b hc
  have u := bounded_left_inverse_at _ _ _ _ _ a v.andE₁
  have t := bounded_left_inverse_at _ _ _ _ _ b u.andE₁
  have z := (inverse_at r p _ g y (Γ := Γ)).eqSymm.eqTrans u.andE₂
  ipra_rw [inverse_at r p c g y] using [subst_inst2,subst_lt]
  exact .andI v.andE₁ (t.andE₂.eqSymm.eqTrans
    ((congrInst2 (inverse r p) z (.eqRefl _)).eqTrans v.andE₂))

theorem right (r p q : PTm 2) (G C g y : PTm n)
    (e : Γ ⊢[PRAAx] laws r p q G C y) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] boundedLeftInverse (inverse r p) r C (pairT g y) := by
  unfold boundedLeftInverse
  ipra_enter [hc] with [e,hg] using [subst_laws]
  exact return_at _ _ _ _ _ _ _ _ e hg hc

theorem permutes_at (P : PTm 3) (r p q : PTm 2) (θ : PTm 1) (G K C d g y : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (size : Γ ⊢[PRAAx] target y ≐ K*C)
    (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] laws r p q G C y) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] permutes (packetProgram (byClass P r) θ) p (operator r θ) G (K*C) d g y := by
  have a := (law_at _ _ _ _ _ _ _ e hg).andE₂.andE₂
  have b := left _ _ _ _ _ _ _ e hg
  unfold permutes
  ipra_enter [hh] with [key,size,hk,a,b] using [subst_block,subst_target,subst_division,
    subst_boundedLeftInverse,subst_carries]
  exact carry P r (inverse r p) θ _ _ _ _ _ _ _ key size hk b
    (division_at _ _ _ _ _ _ _ a hh)

theorem ambient (P : PTm 3) (r p q : PTm 2) (θ : PTm 1) (G K C d y : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (size : Γ ⊢[PRAAx] target y ≐ K*C)
    (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] laws r p q G C y) :
    Γ ⊢[PRAAx] action (packetProgram (byClass P r) θ) p q (operator r θ) G (K*C) d y := by
  unfold action
  ipra_enter [hg] with [key,size,hk,e] using [subst_block,subst_target,subst_step,
    subst_boundedLeftInverse,subst_laws]
  have a := law_at _ _ _ _ _ _ _ e hg
  have b := left _ _ _ _ _ _ _ e hg
  have c := right _ _ _ _ _ _ _ e hg
  exact .andI a.andE₁ <| .andI (isometry_at _ _ _ _ _ _ _ key size hk b c) <|
    .andI (carry P _ _ _ _ _ _ _ _ _ _ key size hk b (start _ _ _ _ e.andE₁ a.andE₂.andE₁))
      (permutes_at P _ _ _ _ _ _ _ _ _ _ key size hk e hg)

#print axioms return_at
#print axioms right
#print axioms permutes_at
#print axioms ambient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
