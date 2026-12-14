import IPRADerivations.Algebra.FiniteSeries.PowerLeading

/-! # The first two nonzero rows of a parameter satisfying Y = z + Yᵐ

Over arbitrary coefficients, the degree-one and degree-m rows are
both the unit. Only the vanishing constant term and m ≥ 2 are needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem parameter_first_power (q F R S N m Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hm : Γ ⊢[PRAAx] le two m)
    (live : Γ ⊢[PRAAx] lt m N) (low : Γ ⊢[PRAAx] jetVanish q F N Y one)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd q F N (indeterminateJet q F R S N) (jetPower q F R S N Y m)) :
    Γ ⊢[PRAAx] entry Y one ≐ coeffUnit q F R S ⋏ entry Y m ≐ coeffUnit q F R S := by
  have h := lt_of_lt_of_le (show Γ ⊢[PRAAx] lt one m from hm) (le_of_lt live)
  have pos := le_trans Common.one_le_two hq
  have sq := unit_square q F R S hq hF hR
  have neutral := (sum_congr q F (.eqRefl (coeffZero q F)) sq.eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ pos).eqTrans sq)
  have tangent : Γ ⊢[PRAAx] entry Y one ≐ coeffUnit q F R S := by
    have nil := jet_vanish_at _ _ _ _ _ _ (jet_vanish_power q F R S N Y one m low) h
      (lt_congr (.eqRefl _) (one_mul _).eqSymm hm)
    refine (entry_congr eq (.eqRefl _)).eqTrans ((jet_add_at _ _ _ _ _ _ h).eqTrans ?_)
    exact (sum_congr _ _ (jet_monomial_hit _ _ _ _ _ _ h (.eqRefl _)) nil).eqTrans
      ((add_comm_vec _ _ _ _).eqTrans neutral)
  refine .andI tangent ((entry_congr eq (.eqRefl _)).eqTrans ((jet_add_at _ _ _ _ _ _ live).eqTrans ?_))
  refine (sum_congr _ _ ?_ (jet_power_linear_lead _ _ _ _ _ _ _ hq hF hR low tangent live)).eqTrans neutral
  exact jet_monomial_miss _ _ _ _ _ _ live (Common.ne_of_lt hm)

#print axioms parameter_first_power

end LeanProofs.IPRA.Algebra.FiniteSeries
