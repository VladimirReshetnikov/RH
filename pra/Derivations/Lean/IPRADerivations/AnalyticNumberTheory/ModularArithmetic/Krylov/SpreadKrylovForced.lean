import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovRecord

/-! Compare orbit coordinates omitted from the record. Every
chain position has its own level, while the extra coordinates
have the middle level r. Only equality of residues is required
on the individual chain edges. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extraLevels (h : PTm 2) (N L r z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift L) (var 0) ⟶
    inst2 h (var 0) (Syn.shift z) ≐ Syn.shift r)

ipra_subst extraLevels [Syn.subst_shift,Syn.shift_subst]

theorem extra_level (h : PTm 2) (N L r z i : PTm n)
    (a : Γ ⊢[PRAAx] extraLevels h N L r z) (hi : Γ ⊢[PRAAx] lt i N)
    (late : Γ ⊢[PRAAx] lt L i) : Γ ⊢[PRAAx] inst2 h i z ≐ r := by
  ipra_elim a at i with [hi,late] using [extraLevels]

theorem same_prefix (d : PTm 2) (p L x y j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] equalMod d p L x y) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] sameProduct d p j x y := by
  unfold sameProduct
  ipra_induct_upto j using [subst_ap2]
  · ipra_rw [prod_zero,prod_zero]
  · ipra_step [ih,hi] with [hp,hj] using [subst_ap2]
    ipra_rw [LeanProofs.IPRA.prod_succ,LeanProofs.IPRA.prod_succ] using [subst_inst2]
    exact rem_mul_congr (Common.pos_of_two_le hp) ih (e.allOpen.wk2.impE (lt_of_lt_of_le hi hj))

theorem forced (b h d : PTm 2) (p N L x y i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] le j L)
    (a : Γ ⊢[PRAAx] leading b h d p N x j) (c : Γ ⊢[PRAAx] leading b h d p N y j)
    (u : Γ ⊢[PRAAx] le j (inst2 h i x)) (v : Γ ⊢[PRAAx] le j (inst2 h i y))
    (e : Γ ⊢[PRAAx] equalMod d p L x y) :
    Γ ⊢[PRAAx] rem (inst2 b i (pairT j x)) p ≐ rem (inst2 b i (pairT j y)) p :=
  (at_front _ _ _ _ _ _ _ _ a hi u).eqTrans
    ((rem_mul_congr (Common.pos_of_two_le hp) (.eqRefl _) (same_prefix _ _ _ _ _ _ hp e hj)).eqTrans
      (at_front _ _ _ _ _ _ _ _ c hi v).eqSymm)

theorem slot (L k i : PTm n) (late : Γ ⊢[PRAAx] lt L i)
    (hi : Γ ⊢[PRAAx] lt i (succ L+k)) : Γ ⊢[PRAAx] lt (monus i (succ L)) k := by
  ipra_le! with [eq_add_of_le late,hi]

theorem extra_orbit (U : PTm 3) (b : PTm 2) (p r k x y i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (late : Γ ⊢[PRAAx] lt (r+r) i)
    (hi : Γ ⊢[PRAAx] lt i (succ (r+r)+k)) (hj : Γ ⊢[PRAAx] le j (r+r))
    (high : Γ ⊢[PRAAx] lt r j) (e : Γ ⊢[PRAAx] panel U b p r k x ≐ panel U b p r k y) :
    Γ ⊢[PRAAx] rem (inst2 b i (pairT j x)) p ≐ rem (inst2 b i (pairT j y)) p := by
  have same := orbit_cell _ _ _ _ _ _ _ _ _ hp (slot _ _ _ late hi) high hj e
  ipra_rw [← eq_add_of_le late] at same using [subst_inst2]
  exact same

#print axioms forced
#print axioms extra_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
