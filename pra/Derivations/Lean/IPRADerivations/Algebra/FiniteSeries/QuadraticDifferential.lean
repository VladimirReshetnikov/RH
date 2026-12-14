import IPRADerivations.Algebra.FiniteSeries.RamifiedDifferentialLaw
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.Monomial

/-! # Replacing a single coefficient in a quadratically weighted differential

For ρ² = p U and U V = 1, a quotient p Ω = ρ H lets us use V Ω
in place of H with one extra power of ρ. All equations allow
unreduced codes, including the distinguished coefficient H. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def replaceEntryBody : PTm 2 :=
  let H := sndT (var 1)
  select (eqb (var 0) (fstT (var 1))) (entry (fstT H) (var 0)) (sndT H)

def replaceEntry (d I W Z : PTm n) :=
  sequence replaceEntryBody d (pairT I (pairT W Z))
ipra_subst replaceEntry [subst_sequence]

theorem replace_entry_at (d I W Z i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (replaceEntry d I W Z) i ≐ select (eqb i I) (entry W i) Z := by
  refine (sequence_decode replaceEntryBody hi).eqTrans ?_
  ipra_eval [replaceEntryBody,subst_select,subst_eqb,subst_entry]

variable [Coefficients]

theorem quadratic_differential_entry (q F R S p ρ U V H Ω : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S ρ two ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (norm : ∀ A : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A)
    (div : Γ ⊢[PRAAx] coeffScale q F p Ω ≐ coeffScale q F one (coeffMul q F R S ρ H)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S ρ two) (coeffMul q F R S V Ω) ≐
      coeffMul q F R S (coeffPower q F R S ρ one) H := by
  have pos := le_trans Common.one_le_two hq
  refine (mul_pair_congr _ _ _ _ root (.eqRefl _)).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_
  have act := (coeff_mul_assoc q F R S U V Ω hq hF hR).eqSymm.eqTrans
    ((mul_pair_congr _ _ _ _ inv (.eqRefl _)).eqTrans (norm Ω))
  refine (scalar_right_congr q F p act).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [Common.mul_one_right,div,coeff_power_succ _ _ _ _ _ zero,coeff_power_zero]
    using [subst_coeffScale,subst_coeffMul]
  exact (norm _).eqSymm.eqTrans (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm

theorem quadratic_differential_row (q F R S d I ρ W Z s : PTm n)
    (hI : Γ ⊢[PRAAx] le one I)
    (exception : Γ ⊢[PRAAx] lt I d ⟶
      coeffMul q F R S (coeffPower q F R S ρ two) Z ≐
        coeffMul q F R S (coeffPower q F R S ρ one) (entry W I))
    (live : Γ ⊢[PRAAx] lt (s*I) d) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S ρ (s+eqb s one))
        (entry (replaceEntry d I W Z) (s*I)) ≐
      coeffMul q F R S (coeffPower q F R S ρ s) (entry W (s*I)) := by
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (replace_entry_at _ _ _ _ _ live)).eqTrans ?_
  ipra_cases (eq_or_ne s one) as [hit,miss] with [hI,exception,live]
  · have eq := (congrMul hit (.eqRefl I)).eqTrans (one_mul _)
    have ex := exception.impE (lt_congr eq (.eqRefl _) live)
    have e := (congrAdd hit (eqb_of_eq hit)).eqTrans (show _ ⊢[PRAAx] one + one ≐ two by ipra_ring)
    ipra_rw [e,select_one _ _ _ (eqb_of_eq eq),eq,hit] using [subst_coeffPower,subst_coeffMul,subst_entry]
    exact ex
  · have ne : neg (s ≐ one) :: Γ ⊢[PRAAx] neg (s*I ≐ I) := by
      refine .impI (miss.wk.impE (Common.mul_cancel_eq (Common.pos_of_one_le hI.wk) ?_))
      exact (mul_comm _ _).eqTrans (Prf.hyp0.eqTrans (Common.mul_one_right _).eqSymm)
    ipra_rw [eqb_of_ne miss,add_zero,select_zero _ _ _ (eqb_of_ne ne)]
      using [subst_coeffPower,subst_coeffMul]

theorem quadratic_differential_law (q F R S d I ρ W Z : PTm n)
    (hI : Γ ⊢[PRAAx] le one I)
    (exception : Γ ⊢[PRAAx] lt I d ⟶
      coeffMul q F R S (coeffPower q F R S ρ two) Z ≐
        coeffMul q F R S (coeffPower q F R S ρ one) (entry W I)) :
    Γ ⊢[PRAAx] ramifiedDifferentialLaw q F R S d I ρ W (replaceEntry d I W Z) := by
  unfold ramifiedDifferentialLaw
  ipra_enter [live] with [hI,exception] using [subst_coeffMul,subst_coeffPower,subst_entry,subst_replaceEntry]
  exact quadratic_differential_row _ _ _ _ _ _ _ _ _ _ hI exception live

#print axioms subst_replaceEntry
#print axioms replace_entry_at
#print axioms quadratic_differential_entry
#print axioms quadratic_differential_row
#print axioms quadratic_differential_law

end LeanProofs.IPRA.Algebra.FiniteSeries
