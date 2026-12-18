import IPRADerivations.Analysis.Polynomials.Valuations.NewtonDeflation

/-!
# A small Newton coefficient among the first j+1

Take j to be the last minimizing index in the input row. A chain of
synthetic divisions gives successive Newton coefficients b₀,…,bⱼ.
At least one has valuation at most the minimum of the input row.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.NewtonDeflation

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {f F t : PTm 2} {m x y z j k G : PTm n}

/-- F is the array of weighted coefficient valuations of the successive quotients.
Its row k is read with parameter (k,y), and t gives the remainder valuations. -/
def chain (F t : PTm 2) (m y z j : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift j)) ⟶ step F F (Syn.shift m)
    (pairT (var 0) (Syn.shift y)) (pairT (succ (var 0)) (Syn.shift y))
    (inst2 t (var 0) (Syn.shift z)))
ipra_subst chain [subst_step,subst_pairT,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem advance (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] chain F t m y z j)
    (bad : Γ ⊢[PRAAx] valLT G (valMinOver t (succ j) z))
    (hk : Γ ⊢[PRAAx] lt k (succ j))
    (ih : Γ ⊢[PRAAx] valLE (valMinOver F m (pairT k y)) G ⋏
      le (k + valArgminLast F m (pairT k y)) j) :
    Γ ⊢[PRAAx] valLE (valMinOver F m (pairT (succ k) y)) G ⋏
      le (succ k + valArgminLast F m (pairT (succ k) y)) j := by
  ipra_specialize h at k as s with [hk] using [chain,subst_step,subst_inst2,subst_pairT]
  have d := decrease hm s
    (valLT_of_le_of_lt ih.andE₁ (valLT_of_lt_of_le bad (valMinOver_le t z hk)))
  refine .andI (valLE_trans d.andE₁ ih.andE₁) ?_
  ipra_le sl d.andE₂ + sl ih.andE₂

private theorem iterate (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] chain F t m y z j)
    (bad : Γ ⊢[PRAAx] valLT G (valMinOver t (succ j) z))
    (start : Γ ⊢[PRAAx] valLE (valMinOver F m (pairT zero y)) G)
    (idx : Γ ⊢[PRAAx] le (valArgminLast F m (pairT zero y)) j)
    (hk : Γ ⊢[PRAAx] le k (succ j)) :
    Γ ⊢[PRAAx] valLE (valMinOver F m (pairT k y)) G ⋏
      le (k + valArgminLast F m (pairT k y)) j := by
  ipra_induct_upto k (⟨valLE_QF _ _,le_QF _ _⟩) using
    [subst_valLE,subst_valMinOver,subst_le,subst_pairT,subst_valArgminLast]
  · exact .andI start (le_congr (zero_add _).eqSymm (.eqRefl _) idx)
  · ipra_step [ih,hi] with [hm,h,bad,hk] using
      [subst_valLE,subst_valMinOver,subst_le,subst_pairT,subst_valArgminLast,subst_valLT,subst_chain]
    exact advance hm h bad (lt_of_lt_of_le hi hk) ih

theorem coefficient_bound (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] chain F t m y z j)
    (start : Γ ⊢[PRAAx] valLE (valMinOver F m (pairT zero y)) G)
    (idx : Γ ⊢[PRAAx] le (valArgminLast F m (pairT zero y)) j) :
    Γ ⊢[PRAAx] valLE (valMinOver t (succ j) z) G := by
  ipra_cases (valLE_or_valLT (valMinOver t (succ j) z) G) as [yes,bad] with [hm,h,start,idx]
  · exact yes
  · have d := (iterate hm h bad start idx (le_refl _)).andE₂
    exact not_succ_le_self j _ (le_trans (le_add_right _ _) d)

/-- Agreement between the initial row and the desired weighted coefficient values. -/
def seed (f F : PTm 2) (m x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ valEq
    (inst2 F (var 0) (pairT zero (Syn.shift y))) (inst2 f (var 0) (Syn.shift x)))
ipra_subst seed [subst_valEq,subst_inst2,subst_pairT,Syn.subst_shift,Syn.shift_subst]

theorem seed_min (a : Γ ⊢[PRAAx] seed f F m x y) :
    Γ ⊢[PRAAx] valEq (valMinOver F m (pairT zero y)) (valMinOver f m x) := by
  refine valMinOver_congr ?_
  ipra_enter [hi] using [subst_valEq,subst_inst2,subst_pairT]
  exact a.allOpen.wk.impE hi

theorem seed_index (hm : Γ ⊢[PRAAx] le one m) (a : Γ ⊢[PRAAx] seed f F m x y) :
    Γ ⊢[PRAAx] le (valArgminLast F m (pairT zero y)) (valArgminLast f m x) := by
  let i := valArgminLast F m (pairT zero y)
  have hi := valArgminLast_lt F (pairT zero y) hm
  ipra_specialize a at i as e with [hi] using [seed,subst_valEq,subst_inst2,subst_pairT]
  have b := valLE_trans e.andE₂ (valLE_trans (valMinOver_eq_valArgminLast F _ hm).andE₂
    (valLE_trans (seed_min a).andE₁ (valMinOver_eq_valArgminLast f x hm).andE₁))
  ipra_cases (lt_or_le (valArgminLast f m x) i) as [bad,ok] with [hi,b]
  · exact (valLE_and_valLT_absurd b (valArgminLast_strict_after f x bad hi)).botE _
  · exact ok

theorem bound (hm : Γ ⊢[PRAAx] le one m) (a : Γ ⊢[PRAAx] seed f F m x y)
    (h : Γ ⊢[PRAAx] chain F t m y z (valArgminLast f m x)) :
    Γ ⊢[PRAAx] valLE (valMinOver t (succ (valArgminLast f m x)) z) (valMinOver f m x) :=
  coefficient_bound hm h (seed_min a).andE₁ (seed_index hm a)

#print axioms coefficient_bound
#print axioms bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.NewtonDeflation
