import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Aggregate

/-!
# Passing back to the actual matrix valuations

Each clipped term is at least its target. Hence an aggregate excess
at most 1/C bounds every individual excess. For C ≥ 2 the upper
clipping endpoint cannot be active, so both bounds also hold for
the actual (possibly a priori infinite) matrix valuations.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T : PTm 2} {p U m H h N z K i j C : PTm n}

private def item (X : PTm 2) (p U m H h N z i j : PTm n) :=
  raw p U m H h N (inst2 X j z) i
ipra_subst item [subst_raw,subst_inst2]

def evaluations (X : PTm 2) : PTm 2 :=
  let i := fstT (var (n := 2) 1)
  let a := fstT (sndT (var (n := 2) 1))
  let b := sndT (sndT (var (n := 2) 1))
  item X (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (sndT b) i (var 0)

def newSum (X : PTm 2) (p U m H h N z K i : PTm n) :=
  valSum (evaluations X) K (pairT i (args p U m H h N z))
ipra_subst newSum [subst_valSum,subst_args]

def each (X T : PTm 2) (p U m H h N z K i C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    valLE (raw (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H) (Syn.shift h) (Syn.shift N)
      (inst2 X (var 0) (Syn.shift z)) (Syn.shift i))
      (valAdd (inst2 T (var 0) (Syn.shift z)) (valFin one (Syn.shift C))))
ipra_subst each [subst_valLE,subst_raw,subst_inst2,subst_valAdd,subst_valFin,Syn.subst_shift,Syn.shift_subst]

theorem evaluations_at (X : PTm 2) (p U m H h N z i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (evaluations X) j (pairT i (args p U m H h N z)) ≐
      raw p U m H h N (inst2 X j z) i := by
  ipra_eval [evaluations,args,subst_item]

private theorem split (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] valLE (cost X T p U m H h N z K i) (valAdd (valSum T K z) (valFin one C))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      valLE (inst2 (valSwapInnerC (array X T)) (var 0) (Syn.shift (pairT i (args p U m H h N z))))
        (valAdd (inst2 T (var 0) (Syn.shift z)) (Syn.shift (valFin one C)))) := by
  refine valSum_le_add_split _ _ _ _ _ _ ?_ ?_ a
  · ipra_enter [hj] using [subst_valLE,subst_inst2,subst_args]
    ipra_rw [cost_at] using [subst_valLE]
    exact valClip_lower _ _ _
  · ipra_enter [hj] with [fin] using [subst_valIsFin,subst_inst2,subst_valSum]
    exact valIsFin_of_valLE_fin (valSum_le_of_mem _ _ hj) fin

private theorem recover (hC : Γ ⊢[PRAAx] le two C) (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] valLE (cost X T p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)))
    (hj : Γ ⊢[PRAAx] lt j K) :
    let v := raw p U m H h N (inst2 X j z) i
    let w := inst2 (valSwapInnerC (array X T)) j (pairT i (args p U m H h N z))
    Γ ⊢[PRAAx] valLE v w ⋏ valLE w (valAdd (inst2 T j z) (valFin one C)) := by
  ipra_specialize split fin a at j as b with [hj] using [subst_valLE,subst_inst2,subst_valAdd]
  have f := valIsFin_of_valLE_fin (valSum_le_of_mem T z hj) fin
  have d := valLT_valFin (Γ := Γ) one C one one (le_trans Common.one_le_two hC) (le_refl _)
    (by ipra_le sl hC)
  have c := valLT_of_le_of_lt b (valAdd_lt_right _ f d)
  refine .andI ?_ b
  exact valLE_trans (valAdd_le_left _ _) (valLE_of_valClip
    (valEq_of_eq (cost_at X T p U m H h N z j i)).andE₂ c)

theorem unclip (hC : Γ ⊢[PRAAx] le two C) (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] valLE (cost X T p U m H h N z K i) (valAdd (valSum T K z) (valFin one C))) :
    Γ ⊢[PRAAx] each X T p U m H h N z K i C ⋏
      valLE (newSum X p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)) := by
  refine .andI ?_ (valLE_trans (valSum_mono _ _ _ _ _ ?_) a)
  · unfold each
    ipra_enter [hj] with [hC,fin,a] using [subst_valLE,subst_raw,subst_inst2,subst_valAdd,subst_valFin,
      subst_valIsFin,subst_valSum,subst_cost]
    have b := recover hC fin a hj
    exact valLE_trans b.andE₁ b.andE₂
  · ipra_enter [hj] with [hC,fin,a] using [subst_valLE,subst_inst2,subst_args,subst_valAdd,subst_valFin,
      subst_valIsFin,subst_valSum,subst_cost]
    exact valLE_trans (valEq_of_eq (evaluations_at _ _ _ _ _ _ _ _ _ _)).andE₁
      (recover hC fin a hj).andE₁

#print axioms unclip

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
