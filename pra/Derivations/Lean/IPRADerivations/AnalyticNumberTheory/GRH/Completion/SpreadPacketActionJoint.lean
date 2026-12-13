import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionAmbient

/-! Combine two class actions with independent lower radices for classes and group labels. This encoding handles both the pair of level primes and a fixed multiplicity of identical orbits. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (boundedRange range_at)
open HeckeColengthFiniteInvolution (boundedLeftInverse bounded_left_inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def joint (r s : PTm 2) (δ β : PTm 1) : PTm 2 :=
  let y := sndT (var 1)
  let g := fstT (var 1)
  let D := inst1 δ y
  let H := inst1 β y
  inst2 r (quo (var 0) D) (pairT (quo g H) y)*D +
    inst2 s (rem (var 0) D) (pairT (rem g H) y)

theorem split (D C i : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i (C*D)) :
    Γ ⊢[PRAAx] lt (quo i D) C ⋏ lt (rem i D) D :=
  .andI (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hd)
    (lt_congr (.eqRefl _) (mul_comm _ _) hi)) (div_mod_at (Common.pos_of_one_le hd)).andE₂

theorem join (D i : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] quo i D*D+rem i D ≐ i :=
  (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans (div_mod_at (Common.pos_of_one_le hd)).andE₁.eqSymm

theorem joint_at (r s : PTm 2) (δ β : PTm 1) (D H i g y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 δ y ≐ D) (b : Γ ⊢[PRAAx] inst1 β y ≐ H) :
    Γ ⊢[PRAAx] inst2 (joint r s δ β) i (pairT g y) ≐
      inst2 r (quo i D) (pairT (quo g H) y)*D+inst2 s (rem i D) (pairT (rem g H) y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g y] (joint r s δ β) ≐ _
  simp only [joint,subst_inst1,subst_inst2,subst_fstT,subst_sndT,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul,PTm.subst_add,
    quo,rem,subst_ap2]
  ipra_rw [fst_pair g y,snd_pair g y] using [subst_inst2,subst_inst1,subst_ap2]
  have f := Common.congrPairT (congrAp2 quoF (.eqRefl g) b) (Prf.eqRefl y)
  have k := Common.congrPairT (congrAp2 remF (.eqRefl g) b) (Prf.eqRefl y)
  exact congrAdd (congrMul (congrInst2 r (congrAp2 quoF (.eqRefl i) d) f) d)
    (congrInst2 s (congrAp2 remF (.eqRefl i) d) k)

theorem joint_parts (r s : PTm 2) (δ β : PTm 1) (D H i g y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 δ y ≐ D) (b : Γ ⊢[PRAAx] inst1 β y ≐ H)
    (hd : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] lt (inst2 s (rem i D) (pairT (rem g H) y)) D) :
    let j := inst2 (joint r s δ β) i (pairT g y)
    Γ ⊢[PRAAx] quo j D ≐ inst2 r (quo i D) (pairT (quo g H) y) ⋏
      rem j D ≐ inst2 s (rem i D) (pairT (rem g H) y) := by
  dsimp only
  ipra_rw [joint_at r s δ β _ _ i g y d b] using [quo,rem,subst_ap2]
  exact BlockSum.qr_block (Common.pos_of_one_le hd) a

#print axioms split
#print axioms join
#print axioms joint_at
#print axioms joint_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
