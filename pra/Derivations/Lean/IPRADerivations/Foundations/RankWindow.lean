import IPRADerivations.Foundations.RiseAlternative
import IPRADerivations.Core.Descent
import IPRADerivations.Core.Pairing

/-! # A nonrise along a prescribed sequence of queries

Starting at zero, ask f for the next address, keeping x as the
second argument. A bound K on the last rank suffices to find an
address b at which the query f(b,x) does not increase the rank. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.RankWindow

open_ipra
open LeanProofs.IPRA.Search (mu)
open RiseAlternative (riseB inst2_riseB inst2_nxB nonrise_of_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def update (f : PTm 2) : PTm 3 := inst2 f (var 1) (var 2)

def address (f : PTm 2) (i x : PTm n) := ap2 (rec2 zero (update f)) i x

ipra_subst address [subst_ap2]

theorem address_succ (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] address f (succ i) x ≐ inst2 f (address f i x) x := by
  have step := rec2_succ (Γ := Γ) zero (update f) i x
  simp only [update,subst_inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_two] at step
  exact step

private def ranks (c f : PTm 2) : PTm 2 := inst2 c (address f (var 0) (var 1)) (var 1)

private theorem ranks_at (c f : PTm 2) (i x : PTm n) :
    inst2 (ranks c f) i x = inst2 c (address f i x) x := by
  change Syn.subst ![i,x] (ranks c f) = _
  simp only [ranks,subst_inst2,subst_address,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def chosen (c f : PTm 2) (K x : PTm n) :=
  address f (mu (riseB (ranks c f)) (succ K) x) x

ipra_subst chosen [subst_address,mu,subst_ap2]

theorem nonrise (c f : PTm 2) {K x : PTm n}
    (cap : Γ ⊢[PRAAx] le (inst2 c (address f (succ K) x) x) K) :
    let b := chosen c f K x
    Γ ⊢[PRAAx] le (inst2 c (inst2 f b x) x) (inst2 c b x) := by
  rw [← ranks_at] at cap
  have hit := (LeastBoundedWitness.lt_of_exists (nonrise_of_bound (ranks c f) cap)).andE₂
  rw [inst2_riseB,inst2_nxB,ranks_at,ranks_at] at hit
  let i := mu (riseB (ranks c f)) (succ K) x
  exact le_congr (congrInst2 c (address_succ f i x) (.eqRefl x)) (.eqRefl _) hit

#print axioms subst_address
#print axioms address_succ
#print axioms subst_chosen
#print axioms nonrise

end LeanProofs.IPRA.Foundations.RankWindow
