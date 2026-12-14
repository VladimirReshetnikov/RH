import IPRADerivations.Algebra.FiniteSeries.MapFourier

/-! # Recover each Fourier row by specializing row one

The same copy of row one serves for every target row h when
the map takes the original parameter to the h-th power of Z. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem specialize_fourier_entry (f : PTm 2) (q F R S p J r s x X Z a b t m K h u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (scal : Γ ⊢[PRAAx] homScale f q F p J x a b)
    (image : Γ ⊢[PRAAx] inst2 f X x ≐ coeffPower p J r s Z h)
    (hm : Γ ⊢[PRAAx] le two m) (hh : Γ ⊢[PRAAx] lt h m) (hu : Γ ⊢[PRAAx] lt u t) :
    Γ ⊢[PRAAx] inst2 f (entry (entry (fourierTable q F R S t m X K a) one) u) x ≐
      entry (entry (fourierTable p J r s t m Z K b) h) u := by
  refine (map_fourier_entry f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal hm hu).eqTrans ?_
  refine (character_entry _ _ _ _ _ _ _ _ _ _ hm hu).eqTrans
    (Prf.eqTrans ?_ (character_entry _ _ _ _ _ _ _ _ _ _ hh hu).eqSymm)
  refine mul_pair_congr _ _ _ _ (.eqRefl _) ?_
  refine (coeff_power_congr _ _ _ _ (point_table_at _ _ _ _ _ _ _ _ hu) (.eqRefl _)).eqTrans ?_
  refine (coeff_power_mul _ _ _ _ _ _ _ hp hJ hr).eqSymm.eqTrans ?_
  refine (coeff_power_congr _ _ _ _ image (Common.mul_one_right _)).eqTrans ?_
  refine (coeff_power_swap _ _ _ _ _ _ _ hp hJ hr).eqTrans ?_
  exact coeff_power_congr _ _ _ _ (point_table_at _ _ _ _ _ _ _ _ hu).eqSymm (.eqRefl _)

theorem specialize_fourier_copy (f : PTm 2) (q F R S p J r s x X Z a b t m K w h c u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (scal : Γ ⊢[PRAAx] homScale f q F p J x a b)
    (image : Γ ⊢[PRAAx] inst2 f X x ≐ coeffPower p J r s Z h)
    (hm : Γ ⊢[PRAAx] le two m) (hh : Γ ⊢[PRAAx] lt h m)
    (hc : Γ ⊢[PRAAx] lt c w) (hu : Γ ⊢[PRAAx] lt u (t*w)) :
    let A := fourierTable q F R S t m X K a
    let B := fourierTable p J r s t m Z K b
    Γ ⊢[PRAAx] inst2 f (entry (entry (copyMatrix q F t m w A) (w*one+c)) u) x ≐
      entry (entry (copyMatrix p J t m w B) (w*h+c)) u := by
  intro A B
  have hw := le_trans (Order.succ_le_succ (zero_le c)) hc
  have hj := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hw) (lt_congr (.eqRefl _) (mul_comm t w) hu)
  ipra_cases (eq_or_ne (rem u w) c) as [eq,ne] with [hp,hJ,hr,hom,scal,image,hm,hh,hc,hu,hj]
  · refine (congrInst2 f (copy_matrix_same _ _ _ _ _ _ _ _ _ hm hc hu eq) (.eqRefl _)).eqTrans ?_
    refine Prf.eqTrans ?_ (copy_matrix_same _ _ _ _ _ _ _ _ _ hh hc hu eq).eqSymm
    exact specialize_fourier_entry f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hJ hr hom scal image hm hh hj
  · refine (congrInst2 f (copy_matrix_other _ _ _ _ _ _ _ _ _ hm hc hu ne) (.eqRefl _)).eqTrans ?_
    exact hom.andE₁.eqTrans (copy_matrix_other _ _ _ _ _ _ _ _ _ hh hc hu ne).eqSymm

#print axioms specialize_fourier_entry
#print axioms specialize_fourier_copy

end LeanProofs.IPRA.Algebra.FiniteSeries
