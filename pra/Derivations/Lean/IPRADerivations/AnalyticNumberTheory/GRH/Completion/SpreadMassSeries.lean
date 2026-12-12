import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkReserve

/-! Telescope the one-step estimates at ranks k through r−1.
No intermediate mass is divided out. M holds the numerators for
a common positive denominator across all the ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassSeries

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadMassStep (step cost)
open SpreadMassClocks (clocks)
open SpreadBesselFactorials (series body body_at)
open SpreadLinkReserve (reserve)
open SpreadLinkRatio (lifts volume places)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (M : PTm 2) (x U V k f s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ step M (Syn.shift x) (Syn.shift U) (Syn.shift V)
    (Syn.shift f) (Syn.shift k+var 0))

def partialBound (M : PTm 2) (x P Q k m f s : PTm n) :=

  le (inst2 M (k+s) x*pw (pw Q (f*(k+m))) s)
    (inst2 M k x*pw (cost f m*pw P (f*(k+m))) s*pw (series k s) f)

ipra_subst partialBound

theorem increment (M : PTm 2) (x P Q U V k m f s : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hs : Γ ⊢[PRAAx] lt s m)
    (clock : Γ ⊢[PRAAx] clocks P Q U V (f*(k+m)))
    (ih : Γ ⊢[PRAAx] partialBound M x P Q k m f s)
    (h : Γ ⊢[PRAAx] step M x U V f (k+s)) :
    Γ ⊢[PRAAx] partialBound M x P Q k m f (succ s) := by
  have col := SpreadMassStep.column M x P Q U V k m f s hf hs clock h
  have e : Γ ⊢[PRAAx] series k (succ s) ≐ series k s*fact (k+s) :=
    (prod_succ body s k).eqTrans (congrMul (.eqRefl _) (body_at k s))
  dsimp only [partialBound] at ih ⊢
  ipra_rw [add_succ,e] using [subst_inst2,SpreadBesselFactorials.subst_series]
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left (pw (pw Q (f*(k+m))) s) col)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (cost f m*pw P (f*(k+m))*pw (fact (k+s)) f) ih)

theorem iterate (M : PTm 2) (x P Q U V k m f s : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hs : Γ ⊢[PRAAx] le s m)
    (clock : Γ ⊢[PRAAx] clocks P Q U V (f*(k+m)))
    (h : Γ ⊢[PRAAx] rows M x U V k f s) :
    Γ ⊢[PRAAx] partialBound M x P Q k m f s := by
  ipra_binduct_upto s using [subst_partialBound]
  · dsimp only [partialBound,series]
    ipra_rw* [add_zero,prod_zero body,pw_zero,pw_base_one] using [subst_inst2]
    ipra_le!
  · ipra_step [ih,hi] with [hf,hs,clock] using [subst_partialBound,SpreadMassClocks.subst_clocks]
    exact increment _ _ _ _ _ _ _ _ _ _ hf (lt_of_lt_of_le hi hs) clock ih (h.allOpen.wk2.impE hi)

theorem total (M : PTm 2) (x P Q U V k ρ f : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (clock : Γ ⊢[PRAAx] clocks P Q U V (f*(k+lifts ρ)))
    (h : Γ ⊢[PRAAx] rows M x U V k f (two*ρ+one)) :
    let m := lifts ρ
    Γ ⊢[PRAAx] volume P Q k f ρ (inst2 M k x*reserve f m)
      (inst2 M (k+(two*ρ+one)) x) (series k (pred m)) := by
  intro m
  have sm : Γ ⊢[PRAAx] le (two*ρ+one) m := by unfold m lifts; ipra_le!
  have e : Γ ⊢[PRAAx] pred m ≐ two*ρ+one :=
    (congrPred (by unfold m lifts; ipra_ring : Γ ⊢[PRAAx] m ≐ succ (two*ρ+one))).eqTrans (pred_succ _)
  have v := iterate M x P Q U V k m f _ hf sm clock h
  have pay : Γ ⊢[PRAAx] le (pw (cost f m) (two*ρ+one)) (two*reserve f m) := by
    unfold cost reserve
    exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
      (pw_le_pw_exp Common.one_le_two (by ipra_le 1+7*𝔞 f*𝔞 m*sl sm :
        Γ ⊢[PRAAx] le (num 7*f*m*(two*ρ+one)) (one+num 7*f*m*m)))
  dsimp only [partialBound] at v
  dsimp only [volume,places]
  ipra_rw [e] using [SpreadBesselFactorials.subst_series]
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) v) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (inst2 M k x*pw P ((two*ρ+one)*f*(k+m))*pw (series k (two*ρ+one)) f) pay)

#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassSeries
