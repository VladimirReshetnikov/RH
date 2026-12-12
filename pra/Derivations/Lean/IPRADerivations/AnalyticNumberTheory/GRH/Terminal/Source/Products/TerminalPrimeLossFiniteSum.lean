import IPRADerivations.Core.Fubini
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.CommonLemmas

/-! Sum the local loss charges through their finite allocation to the
exceptional prime and the three ordinary congruence families. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossFiniteSum

open_ipra
open LeanProofs.IPRA.Common (congrEqb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The contribution of allocation slot (j) to prime index (i). -/
def allocation (target weight : PTm 2) : PTm 3 :=
  eqb (Syn.subst ![var 1,var 2] target) (var 0)*Syn.subst ![var 1,var 2] weight

theorem allocation_at (target weight : PTm 2) (i j x : PTm n) :
    inst3 (allocation target weight) i j x = eqb (inst2 target j x) i*inst2 weight j x := by
  have read : (fun k : Fin 2 => Syn.subst ![i,j,x] (![var 1,var 2] k)) = ![j,x] := by
    funext k
    fin_cases k <;> rfl
  simp only [allocation,inst3,inst2,PTm.subst_mul,subst_eqb,Syn.subst_subst,Syn.subst_var,
    Matrix.cons_val_zero,read]

private theorem column (target weight : PTm 2) (P j x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (pB (allocation target weight)) j (pairT P x)) (inst2 weight j x) := by
  let address := inst2 target j x
  let credit := inst2 weight j x
  have delta : Γ ⊢[PRAAx] ap2 (sumF (colB (allocation target weight))) P (pairT j x) ≐
      ap2 (sumF (dB (var 1))) P (pairT address credit) := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [shift_pairT,shift_pairT,inst2_colB,inst2_dB,allocation_at]
    let j' := Syn.shift j
    let x' := Syn.shift x
    let a' := inst2 target j' x'
    let w' := inst2 weight j' x'
    have aShift : Syn.shift address = a' := by simp only [address,a',j',x',Syn.shift,subst_inst2]
    have wShift : Syn.shift credit = w' := by simp only [credit,w',j',x',Syn.shift,subst_inst2]
    rw [aShift,wShift]
    let Δ := lt (var 0) (Syn.shift P) :: Γ.map Fm.shift
    have first := fst_pair (Γ := Δ) j' x'
    have last := snd_pair (Γ := Δ) j' x'
    have atAddress := congrInst2 target first last
    have atWeight := congrInst2 weight first last
    exact congrMul (congrEqb (atAddress.eqTrans (fst_pair a' w').eqSymm) (.eqRefl _))
      (atWeight.eqTrans (snd_pair a' w').eqSymm)

  have chart := (pB_at (allocation target weight) j P x).eqTrans delta
  refine .orE (lt_or_le address P) ?_ ?_
  · ipra_branch inside with [chart]
    have e : _ ⊢[PRAAx] ap2 (sumF (dB (var 1))) P (pairT address credit) ≐ credit :=
      sum_delta (var 1) inside
    exact le_congr (chart.eqTrans e).eqSymm (.eqRefl credit) (le_refl credit)
  · ipra_branch outside with [chart]
    have e : _ ⊢[PRAAx] ap2 (sumF (dB (var 1))) P (pairT address credit) ≐ zero :=
      sum_delta_zero (var 1) outside
    exact le_congr (chart.eqTrans e).eqSymm (.eqRefl credit) (zero_le credit)

/-- Each local loss can be bounded by one of its allocated terms. -/
theorem row_at_hit (target weight : PTm 2) (i j C x A : PTm n)
    (live : Γ ⊢[PRAAx] lt j C) (hit : Γ ⊢[PRAAx] inst2 target j x ≐ i)
    (up : Γ ⊢[PRAAx] le A (inst2 weight j x)) :
    Γ ⊢[PRAAx] le A (inst2 (oB (allocation target weight)) i (pairT C x)) := by
  have read : Γ ⊢[PRAAx] inst2 (rowB (allocation target weight)) j (pairT i x) ≐ inst2 weight j x := by
    rw [inst2_rowB,allocation_at]
    have eq := ((congrInst2 target (.eqRefl j) (snd_pair i x)).eqTrans hit).eqTrans (fst_pair i x).eqSymm
    exact (congrMul (eqb_of_eq eq) (congrInst2 weight (.eqRefl j) (snd_pair i x))).eqTrans (one_mul _)
  exact le_trans up (le_congr read (oB_at (allocation target weight) i C x).eqSymm
    (sum_term_le (rowB (allocation target weight)) live))

/-- Allocated charges sum to at most the available weight. This
uses one finite Fubini exchange, allowing repeated target primes. -/
theorem paid_params (cost target weight : PTm 2) (P C x y : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      le (inst2 cost (var 0) (Syn.shift x))
        (inst2 (oB (allocation target weight)) (var 0) (Syn.shift (pairT C y))))) :
    Γ ⊢[PRAAx] le (ap2 (sumF cost) P x) (ap2 (sumF weight) C y) := by
  refine le_trans (sum_le_params cost _ x (pairT C y) P rows) ?_
  refine le_congr (fubini (allocation target weight) P C y).eqSymm (.eqRefl _)
    (sum_le_params _ weight (pairT P y) y C ?_)
  ipra_enter [inside]
  exact column target weight (Syn.shift P) (var 0) (Syn.shift y)

theorem paid (cost target weight : PTm 2) (P C x : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      le (inst2 cost (var 0) (Syn.shift x))
        (inst2 (oB (allocation target weight)) (var 0) (Syn.shift (pairT C x))))) :
    Γ ⊢[PRAAx] le (ap2 (sumF cost) P x) (ap2 (sumF weight) C x) :=
  paid_params cost target weight P C x x rows

#print axioms row_at_hit
#print axioms paid_params

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossFiniteSum
