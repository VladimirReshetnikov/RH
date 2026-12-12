import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainConductorUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGainSum
import IPRADerivations.Foundations.SumFlatten
import IPRADerivations.Core.SumTactics

/-! The class-one fibre of the source conductor has one coordinate
in each block of length the base modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassCount

open_ipra
open LeanProofs.IPRA.SumTactics (sum_const_of)
open LeanProofs.IPRA.Foundations.SumFlatten (flB inst2_flB flatten)
open TerminalOriginalPrimeGainSum (classOneMask unitMask subst_classOneMask)
open TerminalGainConductorUnits (lift_unit)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCofinalPlaces (totalPlaceCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawBody : PTm 2 := classOneMask (var 1) (var 0)

theorem raw_at (q τ : PTm n) : inst2 rawBody τ q = classOneMask q τ := by
  simp only [rawBody,inst2,subst_classOneMask,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def body : PTm 2 := unitMask (sndT (var 1)) (var 0)*classOneMask (fstT (var 1)) (var 0)

theorem body_at (q Q τ : PTm n) :
    Γ ⊢[PRAAx] inst2 body τ (pairT q Q) ≐ unitMask Q τ*classOneMask q τ := by
  simp only [body,inst2,unitMask,gcd,subst_ex2,subst_eqb,subst_classOneMask,subst_fstT,subst_sndT,
    PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have unit : Γ ⊢[PRAAx] unitMask (sndT (pairT q Q)) τ ≐ unitMask Q τ :=
    Common.congrEqb (LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize.congrGcd (.eqRefl τ) (snd_pair q Q))
      (.eqRefl one)
  apply congrMul unit
  unfold classOneMask
  exact Common.congrEqb (congrAp2 remF (.eqRefl τ) (fst_pair q Q)) (congrAp2 remF (.eqRefl one) (fst_pair q Q))

private def slot : PTm 3 := eqb (var 1) one

private theorem slot_at (k r z : PTm n) : inst3 slot k r z = eqb r one := by
  simp only [slot,inst3,subst_eqb,Syn.subst_var,PTm.subst_succ,PTm.subst_zero,one,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem slot_sum (q k : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] inst2 (oB slot) k (pairT q zero) ≐ one := by
  refine (oB_at slot k q zero).eqTrans ?_
  let oneBody : PTm 2 := one
  have eq := sum_congr_bounded (Γ := Γ) (rowB slot) (dB oneBody) (pairT k zero) (pairT one zero) q (by
    ipra_enter [_inside]
    rw [inst2_rowB,slot_at,inst2_dB]
    simp only [oneBody,inst2,one,PTm.subst_succ,PTm.subst_zero]
    have read := fst_pair (Γ := lt (var 0) (Syn.shift q)::Γ.map Fm.shift) one zero
    have swap : lt (var 0) (Syn.shift q)::Γ.map Fm.shift ⊢[PRAAx] eqb (var 0) one ≐ eqb one (var 0) := by
      unfold eqb
      exact congrMonus (.eqRefl _) (add_comm _ _)
    exact swap.eqTrans ((Common.congrEqb read.eqSymm (.eqRefl _)).eqTrans (Common.mul_one_right _).eqSymm))
  have point := sum_delta (x := zero) oneBody hq
  simp only [oneBody,inst2,one,PTm.subst_succ,PTm.subst_zero] at point
  exact eq.eqTrans point

theorem raw_count (q c : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] ap2 (sumF rawBody) (c*q) q ≐ c := by
  have raw := sum_congr_bounded (Γ := Γ) rawBody (flB slot) q (pairT q zero) (c*q) (by
    ipra_enter [_inside] with [hq]
    rw [raw_at,inst2_flB,slot_at]
    let q' := Syn.shift q
    have oneRead := (Division.div_mod_of_lt (Common.pos_of_two_le hq) hq).andE₂
    exact Common.congrEqb (congrAp2 remF (.eqRefl _) (fst_pair q' zero).eqSymm) oneRead)
  refine raw.eqTrans ((flatten slot (x := zero) (Common.pos_of_two_le hq) c).eqTrans ?_)
  refine (sum_const_of (oB slot) c one (pairT q zero) ?_).eqTrans (Common.mul_one_right c)
  ipra_enter [_inside] with [hq]
  exact slot_sum (Syn.shift q) (var 0) hq

theorem count (q Q c : PTm n) (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] Q ≐ c*q)
    (units : Γ ⊢[PRAAx] .all ((rem (var 0) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶
      gcd (var 0) (Syn.shift Q) ≐ one)) :
    Γ ⊢[PRAAx] ap2 (sumF body) Q (pairT q Q) ≐ c := by
  have replace := sum_congr_bounded (Γ := Γ) body rawBody (pairT q Q) q Q (by
    ipra_enter [_inside]
    rw [raw_at]
    let i : PTm (n+1) := var 0
    let q' := Syn.shift q
    let Q' := Syn.shift Q
    refine (body_at q' Q' i).eqTrans ?_
    refine .orE (eq_or_ne (rem i q') (rem one q')) ?_ ?_
    · ipra_branch matchClass
      have unit := (units.allOpen.wk.wk).impE matchClass
      exact (congrMul (eqb_of_eq unit) (.eqRefl _)).eqTrans (one_mul _)
    · ipra_branch other
      have vanish := eqb_of_ne other
      exact (mul_eq_zero_of_right vanish).eqTrans vanish.eqSymm)
  exact replace.eqTrans ((congrAp2 (sumF rawBody) read (.eqRefl q)).eqTrans (raw_count q c hq))

#print axioms count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassCount
