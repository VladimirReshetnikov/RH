import IPRADerivations.Algebra.FiniteSeries.FilteredDilation

/-! # Dilation through a finite sum of monomials -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_dilation_congr (q F N p : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] jetDilation q F N p A ≐ jetDilation q F N p B := by
  ipra_rw [h] using [subst_jetDilation]

private def dilatedRows (f g : PTm 2) (q F N p t x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    jetDilation (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift p)
      (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))
omit [Coefficients] in
ipra_subst dilatedRows [subst_jetDilation,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem dilated_slice (f g : PTm 2) (q F N p t x y i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N)
    (rows : Γ ⊢[PRAAx] dilatedRows f g q F N p t x y) :
    Γ ⊢[PRAAx] entry (jetSum g q F N t y) i ≐
      coeffScale q F (pw p i) (entry (jetSum f q F N t x) i) := by
  refine scaled_entry_sum _ _ _ _ _ _ _ _ _ _ hq hi ?_
  ipra_enter [hj] with [hi] using [pw]
  exact (entry_congr (rows.allOpen.wk.impE hj).eqSymm (.eqRefl _)).eqTrans
    (jet_dilation_at _ _ _ _ _ _ hi)

theorem jet_dilation_sum (f g : PTm 2) (q F N p t x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetDilation (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift p)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetDilation q F N p (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  change Γ ⊢[PRAAx] dilatedRows f g q F N p t x y at rows
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,rows] using [subst_jetDilation,subst_jetSum,subst_dilatedRows]
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (dilated_slice _ _ _ _ _ _ _ _ _ _ hq hi rows).eqSymm

theorem jet_dilation_monomial_power (q F R S N p a Y i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let D := jetDilation q F N p
    let act := jetAct q F R S N
    let power := jetPower q F R S N
    Γ ⊢[PRAAx] D (act a (power Y i)) ≐ act a (power (D Y) i) :=
  (jet_dilation_act _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_dilation_power _ _ _ _ _ _ _ _ hq hF hR))

#print axioms jet_dilation_congr
#print axioms jet_dilation_sum
#print axioms jet_dilation_monomial_power

end LeanProofs.IPRA.Algebra.FiniteSeries
