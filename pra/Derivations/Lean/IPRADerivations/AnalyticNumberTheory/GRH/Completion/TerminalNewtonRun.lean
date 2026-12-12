import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonPrefix

/-! Scan forward from an occupied coefficient j. If every
nonempty constant block starting there either proves the desired
bound or extends by one more equal value, then the bound holds.
This includes a final block ending at the leading coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 625000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonRun

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_refl zle_antisym)
open TerminalNewtonPrefix (sorted subst_sorted subst_val subst_sum subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flat (V : ZB) (y j k : PTm n) :=
  ZT.eq (V.sum k y-V.sum j y) (ZT.ofNat (monus k j)*V.val j y)

def running (V : ZB) (m y j k : PTm n) :=
  lt k m ⋏ ZT.eq (V.val k y) (V.val j y) ⋏ flat V y j k

def reached (V : ZB) (m y j k : PTm n) (A : ZT n) :=
  le j k ⟶ zle (V.val j y) A ⋎ running V m y j k

def step (V : ZB) (m y j : PTm n) (A : ZT n) : Fm PTm n :=
  .all (lt (Syn.shift j) (var 0) ⟶ le (var 0) (Syn.shift m) ⟶
    flat V (Syn.shift y) (Syn.shift j) (var 0) ⟶
      zle (V.val (Syn.shift j) (Syn.shift y)) (InductTactics.ztShift A) ⋎
        (lt (var 0) (Syn.shift m) ⋏
          zle (V.val (Syn.shift j) (Syn.shift y)) (V.val (var 0) (Syn.shift y))))

ipra_subst flat [ZT.subst_eq,subst_val,subst_sum]
ipra_subst running [ZT.subst_eq,subst_val,subst_flat]
ipra_subst reached [subst_zle,subst_val,subst_running]
theorem subst_up {k : ℕ} (σ : Fin n → PTm k) (A : ZT n) :
    (InductTactics.ztShift A).subst (Syn.up σ) = InductTactics.ztShift (A.subst σ) := by
  simp only [InductTactics.ztShift,ZT.subst,Syn.subst_subst,Syn.up_succ,Syn.subst_var,Syn.shift]

ipra_subst step [Syn.subst_shift,Syn.shift_subst,subst_zle,subst_val,subst_flat,
  subst_up]

private theorem start (V : ZB) (m y j k : PTm n)
    (h : Γ ⊢[PRAAx] lt j m) (e : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] running V m y j k := by
  ipra_rw [← e] using [subst_running]
  refine .andI h (.andI (ZT.derive rfl) ?_)
  unfold flat
  apply ZT.derive
  simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,natEq (monus_self (Γ := Γ) j),Q.mk_zero,map_zero]
  ring

private theorem extend (V : ZB) (m y j k : PTm n)
    (hj : Γ ⊢[PRAAx] le j k) (h : Γ ⊢[PRAAx] running V m y j k) :
    Γ ⊢[PRAAx] flat V y j (succ k) := by
  have e := ZT.toZ_eq h.andE₂.andE₁
  have d := ZT.toZ_eq h.andE₂.andE₂
  apply ZT.derive
  simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_sum_succ,e,
    natEq (Common.monus_succ_of_le hj),Q.mk_succ,map_add,map_one] at d ⊢
  linear_combination d

private theorem advance (V : ZB) (m y j k : PTm n) (A : ZT n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] lt j m)
    (next : Γ ⊢[PRAAx] step V m y j A)
    (h : Γ ⊢[PRAAx] reached V m y j k A) :
    Γ ⊢[PRAAx] reached V m y j (succ k) A := by
  ipra_specialize next at (succ k) as look using
    [step,subst_flat,subst_zle,subst_val,InductTactics.ztShift_subst_inst]
  refine .impI ?_
  have lo : (le j (succ k) :: Γ) ⊢[PRAAx] le j (succ k) := Prf.hyp0
  ipra_cases (lt_or_le k j) as [last,more] with [lo]
  · exact .orI₂ (start V m y j (succ k) hj.wk.wk (le_antisymm lo last))
  · ipra_cases (h.wk.wk.impE more) as [hit,run] with [more]
    · exact .orI₁ hit
    · have grew := extend V m y j k more run
      have atNext := Order.succ_le_succ more
      have choice := ((look.wk.wk.wk.impE atNext).impE run.andE₁).impE grew
      ipra_cases choice as [hit,again] with [grew,atNext]
      · exact .orI₁ hit
      · have back := TerminalNewtonPrefix.compare V m y j (succ k) ord.wk.wk.wk.wk
          (le_of_lt atNext) again.andE₁
        exact .orI₂ (.andI again.andE₁ (.andI (zle_antisym back again.andE₂) grew))

theorem finish (V : ZB) (m y j : PTm n) (A : ZT n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] lt j m)
    (next : Γ ⊢[PRAAx] step V m y j A) :
    Γ ⊢[PRAAx] zle (V.val j y) A := by
  have reachedAll : ∀ k : PTm n, Γ ⊢[PRAAx] reached V m y j k A := by
    intro k
    ipra_induct k (by exact ⟨trivial,trivial,trivial,trivial,trivial⟩) using [subst_reached]
    · exact .impI (.orI₂ (start V m y j zero hj.wk (le_antisymm Prf.hyp0 (zero_le _))))
    · ipra_step [ih] with [ord,hj,next] using [subst_reached,subst_sorted,subst_step]
      exact advance _ _ _ _ _ _ ord hj next ih
  ipra_cases ((reachedAll m).impE (le_of_lt hj)) as [hit,run]
  · exact hit
  · exact lt_irrefl m _ run.andE₁

#print axioms finish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonRun
