import IPRADerivations.Algebra.FiniteSeries.ProductTop
import IPRADerivations.Algebra.FiniteSeries.Monomial
import IPRADerivations.Algebra.FiniteSeries.Constants

/-! # Vanishing above a degree for sums, scalings, constants and monomials

Companions of `jet_mul_vanish_above` for the operations of the binary Kummer
recursion, and `vanish_above_pred`: a jet vanishing above `k + 1` with zero entry
`k + 1` vanishes above `k`. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_vanish_above_mono (q F N A : PTm n) {a b : PTm n} (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a)
    (hab : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] jetVanishAbove q F N A b := by
  unfold jetVanishAbove
  ipra_enter [hi,hb] with [hA,hab] using [subst_jetVanishAbove,subst_entry,subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,N,A,a,b]
  exact jet_vanish_above_at _ _ _ _ _ _ hA hi (lt_of_le_of_lt hab hb)

theorem jet_add_vanish_above (q F N A B a : PTm n) (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a)
    (hB : Γ ⊢[PRAAx] jetVanishAbove q F N B a) : Γ ⊢[PRAAx] jetVanishAbove q F N (jetAdd q F N A B) a := by
  unfold jetVanishAbove
  ipra_enter [hi,ha] with [hA,hB] using [subst_jetVanishAbove,subst_jetAdd,subst_entry,subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,N,A,B,a]
  exact (jet_add_at _ _ _ _ _ _ hi).eqTrans ((sum_congr _ _ (jet_vanish_above_at _ _ _ _ _ _ hA hi ha)
    (jet_vanish_above_at _ _ _ _ _ _ hB hi ha)).eqTrans (empty_add_empty _ _))

theorem jet_scale_vanish_above (q F N c A a : PTm n) (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) :
    Γ ⊢[PRAAx] jetVanishAbove q F N (jetScale q F N c A) a := by
  unfold jetVanishAbove
  ipra_enter [hi,ha] with [hA] using [subst_jetVanishAbove,subst_jetScale,subst_entry,subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,N,c,A,a]
  exact (jet_scale_at _ _ _ _ _ _ hi).eqTrans ((scalar_right_congr _ _ _
    (jet_vanish_above_at _ _ _ _ _ _ hA hi ha)).eqTrans (scalar_zero_vec _ _ _))

theorem jet_const_vanish_above (q F N X : PTm n) : Γ ⊢[PRAAx] jetVanishAbove q F N (jetConst q F N X) zero := by
  unfold jetVanishAbove
  ipra_enter [hi,ha] using [subst_jetConst,subst_entry,subst_coeffZero]
  have s : _ ⊢[PRAAx] var 0 ≐ succ (pred (var 0)) := Common.pos_of_one_le ha
  refine (sequence_decode constantBody hi).eqTrans ?_
  refine (congrInst2 constantBody s (.eqRefl _)).eqTrans ?_
  exact constant_succ _ _ _ _

theorem jet_monomial_vanish_above (q F N e V : PTm n) :
    Γ ⊢[PRAAx] jetVanishAbove q F N (jetMonomial q F N e V) e := by
  unfold jetVanishAbove
  ipra_enter [hi,he] using [subst_jetMonomial,subst_entry,subst_coeffZero]
  exact jet_monomial_miss _ _ _ _ _ _ hi (.impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) he.wk)))

theorem vanish_above_pred (q F N A k : PTm n) (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A (succ k))
    (htop : Γ ⊢[PRAAx] entry A (succ k) ≐ coeffZero q F) : Γ ⊢[PRAAx] jetVanishAbove q F N A k := by
  unfold jetVanishAbove
  ipra_enter [hi,hk] with [hA,htop] using [subst_jetVanishAbove,subst_entry,subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,N,A,k]
  ipra_cases (lt_or_eq_of_le hk) as [past,same] with [hA,htop,hi]
  · exact jet_vanish_above_at _ _ _ _ _ _ hA hi past
  · exact (entry_congr (.eqRefl _) same.eqSymm).eqTrans htop

#print axioms jet_vanish_above_mono
#print axioms jet_add_vanish_above
#print axioms jet_scale_vanish_above
#print axioms jet_const_vanish_above
#print axioms jet_monomial_vanish_above
#print axioms vanish_above_pred

end LeanProofs.IPRA.Algebra.FiniteSeries
