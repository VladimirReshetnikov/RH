import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassSeries

/-! A factor four of extra slack per rank pays for the reverse
neighbor labels and the finite-precision square count. Multiply
the mass in rank i by 4^(r−i) and apply the ordinary telescope.
Since r−k=m−1, the unused m-th term of the reserve pays all these
factors without changing the final comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassSquareSeries

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadMassStep (bound step cost)
open SpreadMassClocks (clocks)
open SpreadMassSeries (rows partialBound iterate)
open SpreadBesselFactorials (series)
open SpreadLinkReserve (reserve)
open SpreadLinkRatio (lifts volume places)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rescaled (M : PTm 2) : PTm 2 :=
  inst2 M (var 0) (sndT (var 1))*pw (num 4) (monus (fstT (var 1)) (var 0))

def localStep (M : PTm 2) (x U V f i : PTm n) :=
  bound (num 4*inst2 M i x) (inst2 M (succ i) x) U V (f*succ i) (pw (fact i) f)

def bounds (M : PTm 2) (x U V k f s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ localStep M (Syn.shift x) (Syn.shift U)
    (Syn.shift V) (Syn.shift f) (Syn.shift k+var 0))

ipra_subst localStep [SpreadMassStep.subst_bound,fact]
ipra_subst bounds [Syn.subst_shift,Syn.shift_subst]

theorem read (M : PTm 2) (x r i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rescaled M) i (pairT r x) ≐ inst2 M i x*pw (num 4) (monus r i) := by
  ipra_eval [rescaled]
  exact congrMul (congrInst2 _ (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

theorem rebase (M : PTm 2) (x U V r i f : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r)
    (h : Γ ⊢[PRAAx] localStep M x U V f i) :
    Γ ⊢[PRAAx] step (rescaled M) (pairT r x) U V f i := by
  unfold step bound
  ipra_rw [read,read,Common.monus_succ_of_lt hi,pw_succ]
  unfold localStep bound at h
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (pw (num 4) (monus r (succ i))) h)

theorem rows_of_bounds (M : PTm 2) (x U V k f s : PTm n)
    (h : Γ ⊢[PRAAx] bounds M x U V k f s) :
    Γ ⊢[PRAAx] rows (rescaled M) (pairT (k+s) x) U V k f s := by
  ipra_enter [hi]
  exact rebase _ _ _ _ _ _ _ (by ipra_le sl hi) (h.allOpen.wk.impE hi)

theorem payment (f s m : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (hm : Γ ⊢[PRAAx] m ≐ succ s) :
    Γ ⊢[PRAAx] le (pw (num 4) s*pw (cost f m) s) (two*reserve f m) := by
  have e : Γ ⊢[PRAAx] le (two*s+num 7*f*m*s) (one+num 7*f*m*m) := by
    ipra_rw [hm]
    ipra_le 8+5*𝔞 s+7*sl hf*𝔞 (succ s)
  unfold cost reserve
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw_exp Common.one_le_two e)

theorem volume_of_bounds (M : PTm 2) (x P Q U V k ρ f : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (clock : Γ ⊢[PRAAx] clocks P Q U V (f*(k+lifts ρ)))
    (h : Γ ⊢[PRAAx] bounds M x U V k f (two*ρ+one)) :
    let m := lifts ρ
    Γ ⊢[PRAAx] volume P Q k f ρ (inst2 M k x*reserve f m)
      (inst2 M (k+(two*ρ+one)) x) (series k (pred m)) := by
  intro m
  have sm : Γ ⊢[PRAAx] m ≐ succ (two*ρ+one) := by unfold m lifts; ipra_ring
  have e := (congrPred sm).eqTrans (pred_succ _)
  have v := iterate _ _ P Q U V k m f _ hf
    (le_congr (.eqRefl _) sm.eqSymm (le_succ_self _)) clock (rows_of_bounds _ _ _ _ _ _ _ h)
  dsimp only [partialBound] at v
  ipra_rw [read,read,monus_self,add_monus',pw_zero] at v
  dsimp only [volume,places]
  ipra_rw [e] using [SpreadBesselFactorials.subst_series]
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) v) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (inst2 M k x*pw P ((two*ρ+one)*f*(k+m))*pw (series k (two*ρ+one)) f)
      (payment _ _ _ hf sm))

#print axioms volume_of_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassSquareSeries
