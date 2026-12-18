import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Evaluation

/-!
# Recovering actual valuation bounds in the selected column

Each row can use its own exponent. Both the individual estimates
and the total valuation estimate use the original gauge, so the
result can be used again for the next variable.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open CyclotomicAverage (root subst_root args subst_args targets subst_targets target_at)
open RationalCyclotomicLattice (action subst_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T J : PTm 2} {p U m H h N z K r L M C i k : PTm n}

def each (X T J : PTm 2) (p U m H N z K Z C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ valLE
    (evaluate (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H) (Syn.shift N)
      (inst2 X (var 0) (Syn.shift z)) (Syn.shift Z) (inst2 J (var 0) (Syn.shift z)))
    (valAdd (inst2 T (var 0) (Syn.shift z)) (valFin one (Syn.shift C))))
ipra_subst each [subst_valLE,subst_evaluate,subst_inst2,subst_valAdd,subst_valFin,Syn.subst_shift,Syn.shift_subst]

private def item (X J : PTm 2) (p U m H N z Z k : PTm n) :=
  evaluate p U m H N (inst2 X k z) Z (inst2 J k z)
ipra_subst item [subst_evaluate,subst_inst2]

def evaluations (X J : PTm 2) : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  item X J (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (sndT (fstT b)) (sndT b) (fstT (fstT b)) (var 0)

theorem evaluations_at (X J : PTm 2) (p U m H N z Z k : PTm n) :
    Γ ⊢[PRAAx] inst2 (evaluations X J) k (args p U m H Z N z) ≐
      evaluate p U m H N (inst2 X k z) Z (inst2 J k z) := by
  ipra_eval [evaluations,args,subst_item]

def newSum (X J : PTm 2) (p U m H N z K Z : PTm n) :=
  valSum (evaluations X J) K (args p U m H Z N z)
ipra_subst newSum [subst_valSum,subst_args]

private theorem at_index (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hC : Γ ⊢[PRAAx] le two C)
    (lo : Γ ⊢[PRAAx] le M h) (hi : Γ ⊢[PRAAx] le h H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (u : Γ ⊢[PRAAx] powers J z K M) (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] valLE (cost X T J p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)))
    (hk : Γ ⊢[PRAAx] lt k K) :
    let v := evaluate p U m H N (inst2 X k z) (root p U m H h i) (inst2 J k z)
    let w := inst2 (valSwapInnerC (array X T J)) k (pairT i (args p U m H h N z))
    Γ ⊢[PRAAx] valLE v w ⋏ valLE w (valAdd (inst2 T k z) (valFin one C)) := by
  have e := recover hC fin a hk
  have j := powers_at u hk
  exact .andI (valLE_trans (evaluate_eq i hp s hN (target_at t hk).andE₁ j.andE₁ j.andE₂ lo hi).andE₁
    e.andE₁) e.andE₂

theorem transfer (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hC : Γ ⊢[PRAAx] le two C)
    (lo : Γ ⊢[PRAAx] le M h) (hi : Γ ⊢[PRAAx] le h H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (u : Γ ⊢[PRAAx] powers J z K M) (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] valLE (cost X T J p U m H h N z K i) (valAdd (valSum T K z) (valFin one C))) :
    let Z := root p U m H h i
    Γ ⊢[PRAAx] each X T J p U m H N z K Z C ⋏
      valLE (newSum X J p U m H N z K Z) (valAdd (valSum T K z) (valFin one C)) := by
  refine .andI ?_ (valLE_trans (valSum_mono _ _ _ _ _ ?_) a)
  · unfold each
    ipra_enter [hk] with [hp,s,hN,hC,lo,hi,t,u,fin,a] using [subst_prime,subst_action,subst_targets,
      subst_powers,subst_valIsFin,subst_valSum,subst_cost,subst_valLE,subst_evaluate,subst_inst2,
      subst_valAdd,subst_valFin,subst_root]
    have e := at_index hp s hN hC lo hi t u fin a hk
    exact valLE_trans e.andE₁ e.andE₂
  · ipra_enter [hk] with [hp,s,hN,hC,lo,hi,t,u,fin,a] using [subst_prime,subst_action,subst_targets,
      subst_powers,subst_valIsFin,subst_valSum,subst_cost,subst_valLE,subst_args,subst_inst2,
      subst_valAdd,subst_valFin,subst_root]
    exact valLE_trans (valEq_of_eq (evaluations_at _ _ _ _ _ _ _ _ _ _)).andE₁
      (at_index hp s hN hC lo hi t u fin a hk).andE₁

#print axioms evaluations_at
#print axioms transfer

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
