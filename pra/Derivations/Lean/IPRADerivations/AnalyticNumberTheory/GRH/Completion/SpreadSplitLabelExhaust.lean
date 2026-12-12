import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelUnitOrbit

/-! Every position in a block of N conjugates occurs.
Rotating the first unit preserves its canonical word, and
the rotation slot is recovered without ambiguity. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

theorem fill (p m N l j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (hl : Γ ⊢[PRAAx] lt l (population p m N)) (hj : Γ ⊢[PRAAx] lt j N) :
    let x := params p m N
    let w := label canonical (pw p N) m x l
    let a := first canonical m x w
    let b := rotate p m a j
    let i := size totBody b m
    Γ ⊢[PRAAx] lt i (phi m) ⋏ address canonical p m N x i ≐ l*N+j := by
  intro x w a b i
  have hn := lt_of_le_of_lt (zero_le _) hj
  ipra_obtain ⟨_,r,ha,u,e⟩ := label_at canonical (pw p N) m x l hl
  have h := in_orbit p m N a b j hj (.eqRefl _)
  have hb := orbit_small _ _ _ _ _ ha h
  have v := orbit_unit _ _ _ _ _ q ha u h
  ipra_obtain ⟨hi,f⟩ := unit_rank m b hb v
  have g := (leader_iff _ _ _ _ _ q hn ha hb).andE₂.impE h
  have z : Γ ⊢[PRAAx] inst2 canonical b x ≐ w :=
    (canonical_at _ _ _ _).eqTrans
      (g.eqSymm.eqTrans ((canonical_at _ _ _ _).eqSymm.eqTrans e))
  refine .andI hi ?_
  dsimp only [address]
  ipra_rw [f,z] using [subst_slot,subst_first,subst_inst2,subst_offset]
  exact congrAdd (congrMul r (.eqRefl _)) (slot_rotate _ _ _ _ _ hp q u hj)

theorem exhaust (p m N k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (hn : Γ ⊢[PRAAx] le one N) (hk : Γ ⊢[PRAAx] lt k (N*population p m N)) :
    let x := params p m N
    let i := recover canonical p m N x k
    Γ ⊢[PRAAx] lt i (phi m) ⋏ address canonical p m N x i ≐ k := by
  have pos := Common.pos_of_one_le hn
  have d := div_mod_at (x := k) pos
  ipra_obtain ⟨hi,e⟩ := fill p m N _ _ hp q (Division.quo_lt_of_lt_mul pos hk) d.andE₂
  exact .andI hi (e.eqTrans ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans d.andE₁.eqSymm))

#print axioms fill
#print axioms exhaust

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
