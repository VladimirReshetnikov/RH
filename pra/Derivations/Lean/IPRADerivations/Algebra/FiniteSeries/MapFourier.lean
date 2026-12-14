import IPRADerivations.Algebra.FiniteSeries.FourierFrame
import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.CoordinateCopies

/-! # Transport Fourier entries through a coefficient homomorphism

The common scale may use a different representative in the target.
The copy count is arbitrary, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_fourier_entry (f : PTm 2) (q F R S p J r s x Z a b t m K h u : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (scal : Γ ⊢[PRAAx] homScale f q F p J x a b)
    (hh : Γ ⊢[PRAAx] lt h m) (hu : Γ ⊢[PRAAx] lt u t) :
    Γ ⊢[PRAAx] inst2 f (entry (entry (fourierTable q F R S t m Z K a) h) u) x ≐
      entry (entry (fourierTable p J r s t m (inst2 f Z x) K b) h) u := by
  refine (congrInst2 f (character_entry _ _ _ _ _ _ _ _ _ _ hh hu) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (character_entry _ _ _ _ _ _ _ _ _ _ hh hu).eqSymm
  refine (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (mul_pair_congr _ _ _ _ ?_ ?_)
  · exact (coeff_map_scale f _ _ _ _ _ _ _ _ scal).eqTrans
      (scalar_right_congr _ _ _ hom.andE₂.andE₁)
  · refine (coeff_map_power f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (coeff_power_congr _ _ _ _ ?_ (.eqRefl _))
    refine (congrInst2 f (point_table_at _ _ _ _ _ _ _ _ hu) (.eqRefl _)).eqTrans ?_
    exact (coeff_map_power f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (point_table_at _ _ _ _ _ _ _ _ hu).eqSymm

theorem map_fourier_copy (f : PTm 2) (q F R S p J r s x Z a b t m K w i u : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (scal : Γ ⊢[PRAAx] homScale f q F p J x a b)
    (hi : Γ ⊢[PRAAx] lt i (w*m)) (hu : Γ ⊢[PRAAx] lt u (t*w)) :
    let A := fourierTable q F R S t m Z K a
    let B := fourierTable p J r s t m (inst2 f Z x) K b
    Γ ⊢[PRAAx] inst2 f (entry (entry (copyMatrix q F t m w A) i) u) x ≐
      entry (entry (copyMatrix p J t m w B) i) u := by
  intro A B
  have hw := Order.lt_of_mul_lt_mul_right
    (lt_congr (zero_mul m).eqSymm (.eqRefl _) (lt_of_le_of_lt (zero_le i) hi))
  have pos := Common.pos_of_one_le hw
  have dec := div_mod_at (x := i) pos
  have hh := Division.quo_lt_of_lt_mul pos hi
  have hj := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm t w) hu)
  ipra_rw [dec.andE₁] using [subst_entry,subst_inst2]
  ipra_cases (eq_or_ne (rem u w) (rem i w)) as [eq,ne] with [hom,scal,hh,hu,hj,dec]
  · refine (congrInst2 f (copy_matrix_same _ _ _ _ _ _ _ _ _ hh dec.andE₂ hu eq) (.eqRefl _)).eqTrans ?_
    refine Prf.eqTrans ?_ (copy_matrix_same _ _ _ _ _ _ _ _ _ hh dec.andE₂ hu eq).eqSymm
    exact map_fourier_entry f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal hh hj
  · refine (congrInst2 f (copy_matrix_other _ _ _ _ _ _ _ _ _ hh dec.andE₂ hu ne) (.eqRefl _)).eqTrans ?_
    exact hom.andE₁.eqTrans (copy_matrix_other _ _ _ _ _ _ _ _ _ hh dec.andE₂ hu ne).eqSymm

#print axioms map_fourier_entry
#print axioms map_fourier_copy

end LeanProofs.IPRA.Algebra.FiniteSeries
