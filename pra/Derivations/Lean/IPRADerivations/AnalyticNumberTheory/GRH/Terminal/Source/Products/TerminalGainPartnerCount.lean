import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPartnerMatch
import IPRADerivations.Core.EvalTactics

/-! Count the single source coordinate that takes the selected
place's marking under the actual partner action. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPartnerCount

open_ipra
open TerminalOriginalPrimeGain (partnerAt)
open TerminalGainPartnerUnit (factor)
open TerminalGainPartnerMatch (preimage preimage_range marked_hit)
open TerminalOriginalPrimeGainSum (unitMask classOneMask subst_classOneMask)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (res inv bC bS bT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_gcd {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd,subst_ex2,PTm.subst_succ]

theorem shift_unit_lift (q Q j : PTm n) (h : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx] (rem (Syn.shift j) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶
      gcd (Syn.shift j) (Syn.shift Q) ≐ one := by
  simpa only [Fm.shift,Syn.shift,Fm.subst_imp,Fm.subst_eq,rem,subst_ap2,subst_gcd,
    one,PTm.subst_succ,PTm.subst_zero] using h.shift

private theorem subst_factor {m : ℕ} (σ : Fin n → PTm m) (Q j : PTm n) :
    Syn.subst σ (factor Q j) = factor (Syn.subst σ Q) (Syn.subst σ j) := by
  simp only [factor,gcd,subst_ex2,rem,subst_ap2,subst_eqb,PTm.subst_mul,PTm.subst_add,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,one]

private theorem subst_preimage {m : ℕ} (σ : Fin n → PTm m) (Q j r : PTm n) :
    Syn.subst σ (preimage Q j r) = preimage (Syn.subst σ Q) (Syn.subst σ j) (Syn.subst σ r) := by
  simp only [preimage,res,inv,bC,bS,bT,rem,subst_ap2,PTm.subst_add,PTm.subst_mul,
    PTm.subst_monus,PTm.subst_pred,subst_eqb,gcd,subst_ex2,Bezout.subst_cur,
    PTm.subst_succ,PTm.subst_zero,subst_factor]

private theorem subst_unitMask {m : ℕ} (σ : Fin n → PTm m) (Q τ : PTm n) :
    Syn.subst σ (unitMask Q τ) = unitMask (Syn.subst σ Q) (Syn.subst σ τ) := by
  simp only [unitMask,gcd,subst_ex2,subst_eqb,PTm.subst_succ,PTm.subst_zero,one]

def cell (q Q j τ r : PTm n) :=
  (unitMask Q τ*classOneMask q τ)*eqb (rem (τ*factor Q j) Q) r

ipra_subst cell [subst_unitMask,subst_classOneMask,subst_factor,rem,subst_ap2,subst_eqb]

def data (q Q j r : PTm n) := pairT (pairT q Q) (pairT j r)

ipra_subst data

private def readCell (τ z : PTm n) :=
  cell (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) τ (sndT (sndT z))

ipra_subst readCell [subst_cell]

def body : PTm 2 := readCell (var 0) (var 1)

theorem body_at (q Q j τ r : PTm n) :
    Γ ⊢[PRAAx] inst2 body τ (data q Q j r) ≐ cell q Q j τ r := by
  ipra_eval [body,subst_readCell]
  dsimp only [readCell,data]
  ipra_pair_simp

theorem count (q Q j r : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd q Q) (hr : Γ ⊢[PRAAx] lt r Q)
    (unitLift : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one)
    (unit : Γ ⊢[PRAAx] gcd r Q ≐ one) (minus : Γ ⊢[PRAAx] rem (r+one) q ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF body) Q (data q Q j r) ≐ classOneMask q j := by
  let P := preimage Q j r
  let m := classOneMask q j
  let oneBody : PTm 2 := one
  have lift := shift_unit_lift q Q j unitLift
  have unitShift := Gcd.shift_coprime unit
  have outer := sum_scale_bounded (Γ := Γ) body (dB oneBody) Q m (pairT P zero) (data q Q j r) (by
    ipra_enter [τRange] with [hq,hQ,div,hr,minus]
      using [P,m,subst_data,subst_preimage,subst_classOneMask,rem,subst_gcd,subst_ap2]
    let Δ := lt (var 0) (Syn.shift Q)::Γ.map Fm.shift
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let p := preimage (sh Q) (sh j) (sh r)
    let k := classOneMask (sh q) (sh j)
    rw [inst2_dB]
    simp only [oneBody,inst2,one,PTm.subst_succ,PTm.subst_zero]
    have marked := marked_hit (sh q) (sh Q) (sh j) i (sh r) hq hQ div τRange hr lift.wk unitShift.wk minus
    have swap : Δ ⊢[PRAAx] eqb i p ≐ eqb p i := by
      unfold eqb
      exact congrMonus (.eqRefl _) (add_comm _ _)
    have projection := (Common.congrEqb (fst_pair (Γ := Δ) p zero).eqSymm (.eqRefl i))
    have right := (swap.eqTrans projection).eqTrans (Common.mul_one_right _).eqSymm
    exact (body_at (sh q) (sh Q) (sh j) i (sh r)).eqTrans (marked.eqTrans (congrMul (.eqRefl k) right)))
  have point := sum_delta (x := zero) oneBody (preimage_range Q j r hQ)
  simp only [oneBody,inst2,one,PTm.subst_succ,PTm.subst_zero] at point
  exact outer.eqTrans ((congrMul (.eqRefl m) point).eqTrans (Common.mul_one_right m))

#print axioms count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPartnerCount
