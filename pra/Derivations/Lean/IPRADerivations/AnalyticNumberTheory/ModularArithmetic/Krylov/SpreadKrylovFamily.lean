import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovMoments

/-! A list of actual covectors, without the extra digit variables
of the counting argument. The list only has to supply pairwise
distinctness and the first L+1 evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repeated (W : PTm 2) : PTm 2 :=
  inst2 W (var 0) (sndT (sndT (var 1)))

def observed (W v c : PTm 2) (p N L z i : PTm n) :=
  Fm.all (le (var 0) (Syn.shift L) ⟶
    rem (dot W v (Syn.shift N) (pairT (Syn.shift i) (Syn.shift z)) (pairT (var 0) (Syn.shift z)))
      (Syn.shift p) ≐ rem (inst2 c (var 0) (Syn.shift z)) (Syn.shift p))

def uniqueAt (W : PTm 2) (p N z B i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    equalMod W (Syn.shift p) (Syn.shift N) (pairT (Syn.shift i) (Syn.shift z))
      (pairT (var 0) (Syn.shift z)) ⟶ Syn.shift i ≐ var 0)

def family (W v c : PTm 2) (p N L z B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    observed W v c (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift z) (var 0) ⋏
    uniqueAt W (Syn.shift p) (Syn.shift N) (Syn.shift z) (Syn.shift B) (var 0))

ipra_subst observed [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]
ipra_subst uniqueAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst family [Syn.subst_shift,Syn.shift_subst]

theorem repeated_at (W : PTm 2) (p L z i t : PTm n) :
    Γ ⊢[PRAAx] inst2 (repeated W) t (input p L z i) ≐
      inst2 W t (pairT (quo i (pw p (succ L))) z) := by
  unfold input
  ipra_eval [repeated]
  exact congrInst2 _ (.eqRefl _) (by ipra_pair_simp)

theorem repeated_dot (W v : PTm 2) (p N L z i y : PTm n) :
    Γ ⊢[PRAAx] dot (repeated W) v N (input p L z i) y ≐
      dot W v N (pairT (quo i (pw p (succ L))) z) y := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] using [subst_input]
  ipra_rw [mixed_at, mixed_at W, repeated_at] using [subst_inst2]

theorem repeated_eq (W : PTm 2) (p N L z i j : PTm n)
    (h : Γ ⊢[PRAAx] equalMod (repeated W) p N (input p L z i) (input p L z j)) :
    Γ ⊢[PRAAx] equalMod W p N (pairT (quo i (pw p (succ L))) z)
      (pairT (quo j (pw p (succ L))) z) := by
  unfold equalMod
  ipra_enter [ht]
  have e := h.allOpen.wk.impE ht
  simp only [Syn.shift,subst_input] at e
  exact (congrAp2 remF (repeated_at _ _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans
    (e.eqTrans (congrAp2 remF (repeated_at _ _ _ _ _ _) (.eqRefl _)))

theorem member (W v c : PTm 2) (p N L z B i : PTm n)
    (h : Γ ⊢[PRAAx] family W v c p N L z B) (hi : Γ ⊢[PRAAx] lt i B) :
    Γ ⊢[PRAAx] observed W v c p N L z i ⋏ uniqueAt W p N z B i := by
  ipra_elim h at i with [hi] using [family,subst_observed,subst_uniqueAt]

theorem repeated_value (W v c : PTm 2) (p N L z i t : PTm n)
    (hi : Γ ⊢[PRAAx] observed W v c p N L z (quo i (pw p (succ L))))
    (ht : Γ ⊢[PRAAx] le t L) :
    Γ ⊢[PRAAx] rem (dot (repeated W) v N (input p L z i) (pairT t z)) p ≐ rem (inst2 c t z) p := by
  refine (congrAp2 remF (repeated_dot _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  ipra_elim hi at t with [ht] using [observed,subst_dot]

#print axioms repeated_value
#print axioms repeated_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
