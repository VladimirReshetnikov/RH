import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Probability.TowerCommonDen

/-! # A common multiple of the positive terms of a bounded list

Replace zero entries by one before multiplying. This gives a positive
common multiple without needing any hypotheses at unused indices.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PositiveCommonMultiple

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open LeanProofs.IPRA.Probability.TowerCommonDen (dvd_prod_term)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x i : PTm n} {f g : PTm 2}

def multiple (f : PTm 2) (N x : PTm n) := ap2 (prodF (succ (pred f))) N x
ipra_subst multiple

def paired (f g : PTm 2) (N x : PTm n) := multiple f N x * multiple g N x
ipra_subst paired [subst_multiple]

private theorem term (f : PTm 2) (i x : PTm n) :
    inst2 (succ (pred f)) i x = succ (pred (inst2 f i x)) := by
  simp only [inst2,PTm.subst_succ,PTm.subst_pred]

theorem positive (f : PTm 2) (N x : PTm n) : Γ ⊢[PRAAx] le one (multiple f N x) := by
  apply prod_one_le_bounded
  refine .allI (.impI ?_)
  rw [term]
  exact Common.one_le_succ _

theorem divides (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] le one (inst2 f i x)) :
    Γ ⊢[PRAAx] dvd (inst2 f i x) (multiple f N x) := by
  have t := dvd_prod_term (succ (pred f)) (x := x) (by
    rw [term]
    exact Common.pos_of_one_le (Common.one_le_succ _)) hi
  rw [term] at t
  exact dvd_congr_left (Common.pos_of_one_le h).eqSymm t

theorem paired_positive (f g : PTm 2) (N x : PTm n) : Γ ⊢[PRAAx] le one (paired f g N x) :=
  Common.one_le_mul _ _ (positive f N x) (positive g N x)

theorem divides_left (g : PTm 2) (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] le one (inst2 f i x)) :
    Γ ⊢[PRAAx] dvd (inst2 f i x) (paired f g N x) :=
  dvd_mul' (Common.pos_of_one_le h) _ (divides hi h)

theorem divides_right (f : PTm 2) (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] le one (inst2 g i x)) :
    Γ ⊢[PRAAx] dvd (inst2 g i x) (paired f g N x) := by
  exact (congrAp2 remF (mul_comm (multiple f N x) (multiple g N x)) (.eqRefl _)).eqTrans
    (divides_left f hi h)

#print axioms paired_positive
#print axioms divides_left
#print axioms divides_right

end LeanProofs.IPRA.Foundations.PositiveCommonMultiple
