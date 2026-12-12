import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseArithmetic
import IPRADerivations.Core.LogicTactics

/-! Each unit of the relative cyclotomic conductor has a computed
unit lift to the common conductor that fixes the quadratic subphase. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRelativePhaseLabels

open_ipra
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (crt_surj crt_reduced_inv rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_eq')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_one_of_dvd_one)
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P d a : PTm n) := pairT P (pairT d a)
def flag (P d a z : PTm n) := monus one (eqb (rem z P) a)+monus one (eqb (rem z d) one)
def body : PTm 2 := flag (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def selected (P d a : PTm n) := Search.mu body (P*d) (data P d a)

ipra_subst data
ipra_subst flag [rem]
ipra_subst selected [Search.mu,subst_data]

private theorem flag_at (P d a z : PTm n) :
    Γ ⊢[PRAAx] inst2 body z (data P d a) ≐ flag P d a z := by
  simp only [body,inst2,subst_flag,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have tail := snd_pair (Γ := Γ) P (pairT d a)
  ipra_congr (flag (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst tail).eqTrans (fst_pair d a),(congrSnd tail).eqTrans (snd_pair d a),.eqRefl z]
    using [subst_flag]

private theorem flag_zero (P d a z : PTm n) (first : Γ ⊢[PRAAx] rem z P ≐ a)
    (second : Γ ⊢[PRAAx] rem z d ≐ one) : Γ ⊢[PRAAx] flag P d a z ≐ zero :=
  (congrAdd
    ((congrMonus (.eqRefl _) (eqb_of_eq first)).eqTrans (monus_self one))
    ((congrMonus (.eqRefl _) (eqb_of_eq second)).eqTrans (monus_self one))).eqTrans (zero_add _)

private theorem find (P d a : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hd₂ : Γ ⊢[PRAAx] lt one d)
    (cop : Γ ⊢[PRAAx] gcd P d ≐ one) (ha : Γ ⊢[PRAAx] lt a P) :
    Γ ⊢[PRAAx] lt (selected P d a) (P*d) ⋏ flag P d a (selected P d a) ≐ zero := by
  refine .exE (crt_surj hP hd cop ha hd₂) ?_
  let S (u : PTm n) := Syn.shift u
  let z : PTm (n+1) := var 0
  let Δ := (lt z (S (P*d)) ⋏ (rem z (S P) ≐ S a ⋏ rem z (S d) ≐ S one)) :: Γ.map Fm.shift
  have hit : Δ ⊢[PRAAx] lt z (S P*S d) ⋏ (rem z (S P) ≐ S a ⋏ rem z (S d) ≐ one) := by
    simpa only [Δ,S,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,one] using
      (show Δ ⊢[PRAAx] lt z (S (P*d)) ⋏ (rem z (S P) ≐ S a ⋏ rem z (S d) ≐ S one) from Prf.hyp0)
  have valid := (flag_at (Γ := Δ) (S P) (S d) (S a) z).eqTrans
    (flag_zero (S P) (S d) (S a) z hit.andE₂.andE₁ hit.andE₂.andE₂)
  have found := Search.search_found valid hit.andE₁
  have read := (flag_at (Γ := Δ) (S P) (S d) (S a) (selected (S P) (S d) (S a))).eqSymm.eqTrans found.andE₂.andE₁
  simpa only [Δ,S,Syn.shift,Fm.shift,Fm.subst_and,Fm.subst_eq,subst_lt,subst_selected,subst_flag,selected,PTm.subst_mul,
    PTm.subst_zero,PTm.subst_succ,one,Search.mu,subst_ap2,subst_data,z]
    using (.andI found.andE₁ read : Δ ⊢[PRAAx] _)

theorem residues (P d a : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one d)
    (cop : Γ ⊢[PRAAx] gcd P d ≐ one) (ha : Γ ⊢[PRAAx] lt a P)
    (unitAct : Γ ⊢[PRAAx] gcd a P ≐ one) :
    let z := selected P d a
    Γ ⊢[PRAAx] lt z (P*d) ⋏ rem z P ≐ a ⋏ rem z d ≐ one ⋏ gcd z (P*d) ≐ one := by
  intro z
  have pPos := Common.pos_of_one_le hP
  have dPos := Common.pos_of_one_le (le_of_lt hd)
  have picked := find P d a pPos dPos hd cop ha
  have first := Common.eq_of_eqb_compl_zero (add_eq_zero_left picked.andE₂)
  have second := Common.eq_of_eqb_compl_zero (add_eq_zero_right picked.andE₂)
  have reduced₁ : Γ ⊢[PRAAx] gcd (rem z P) P ≐ one :=
    (LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize.congrGcd first (.eqRefl P)).eqTrans unitAct
  have oneRel : Γ ⊢[PRAAx] gcd one d ≐ one :=
    eq_one_of_dvd_one (LeanProofs.IPRA.AnalyticNumberTheory.Euler.gcd_positive_of_right dPos)
      (gcd_dvd_at (LeanProofs.IPRA.AnalyticNumberTheory.Euler.gcd_positive_of_right (a := one) dPos)).andE₁
  have reduced₂ : Γ ⊢[PRAAx] gcd (rem z d) d ≐ one :=
    (LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize.congrGcd second (.eqRefl d)).eqTrans oneRel
  exact .andI picked.andE₁ (.andI first (.andI second (crt_reduced_inv pPos dPos reduced₁ reduced₂)))

/-- Reducing a multiple in the common conductor scales the original residue. -/
theorem scaled_remainder (m P x : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rem (m*x) (m*P) ≐ m*rem x P := by
  have mp := Common.pos_of_one_le hm
  have pp := Common.pos_of_one_le hP
  have div := div_mod_at (x := x) pp
  have expr : Γ ⊢[PRAAx] m*x ≐ (m*P)*quo x P+m*rem x P :=
    (congrMul (.eqRefl m) div.andE₁).eqTrans (by ipra_ring)
  exact rem_eq' (pos_mul mp pp) expr (Order.mul_lt_mul_left hm div.andE₂)

/-- The common unit phase changes the P-th generator to its prescribed
unit power. The identity holds on the finite observation programs. -/
theorem cyclotomic_at (P d a p z : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (atP : Γ ⊢[PRAAx] rem z P ≐ a) :
    Γ ⊢[PRAAx] rootSample p (P*d) (rem (d*z) (P*d)) ≐ rootSample p P a := by
  have ord := mul_comm (Γ := Γ) P d
  have res := (congrAp2 remF (.eqRefl (d*z)) ord).eqTrans
    ((scaled_remainder d P z hd hP).eqTrans (congrMul (.eqRefl d) atP))
  refine Prf.eqTrans ?_ (rootSample_scale_order p P a d hP hd)
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,ord,res] using [subst_rootSample]

/-- The same common phase fixes every component of the original
quadratic Gauss basis. -/
theorem quadratic_at (P d p z i : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one d)
    (atD : Γ ⊢[PRAAx] rem z d ≐ one) :
    Γ ⊢[PRAAx] rootSample p (P*d) (rem (P*(z*i)) (P*d)) ≐ rootSample p d (rem i d) := by
  have hD := le_of_lt hd
  have dPos := Common.pos_of_one_le hD
  have base := rem_small dPos hd
  have modEq : Γ ⊢[PRAAx] rem (z*i) d ≐ rem i d :=
    (rem_mul_congr dPos (atD.eqTrans base.eqSymm) (.eqRefl (rem i d))).eqTrans
      (congrAp2 remF (one_mul i) (.eqRefl d))
  have res := (scaled_remainder P d (z*i) hP hD).eqTrans (congrMul (.eqRefl P) modEq)
  refine Prf.eqTrans ?_ (rootSample_scale_order p d (rem i d) P hD hP)
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl (P*d),res] using [subst_rootSample]

#print axioms residues
#print axioms cyclotomic_at
#print axioms quadratic_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRelativePhaseLabels
