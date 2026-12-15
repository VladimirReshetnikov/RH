import IPRADerivations.Foundations.PairedWords
import IPRADerivations.Foundations.MaximalContexts.Model

/-! Bounds on word indices in arbitrary models. No generator is required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MaximalContexts (Uses close prepend)
open LeanProofs.IPRA.Foundations.PairedWords

variable {M : PRAModel} {u : M.V}

theorem model_quotient_bound (d k : PTm 1) (hk : le one k ∈ theory M u) :
    le (succ (quo d k)) (succ d) ∈ theory M u :=
  close (maximal M u) (prepend hk (by simp [Uses] : Uses (theory M u) []))
    (Order.succ_le_succ (Division.quo_le_self (Common.pos_of_one_le Prf.hyp0)))

theorem model_half_bound (d : PTm 1) :
    le (succ (quo d two)) (succ d) ∈ theory M u :=
  model_quotient_bound d two (close (maximal M u) (by simp [Uses] : Uses (theory M u) [])
    Common.one_le_two)

theorem model_length_bound {d L : PTm 1} (hL : lt L (succ (quo d two)) ∈ theory M u) :
    le L d ∈ theory M u :=
  close (maximal M u) (prepend hL (by simp [Uses] : Uses (theory M u) []))
    (le_trans (Common.le_of_lt_succ Prf.hyp0) (Division.quo_le_self Common.two_pos))

theorem model_span_bound (r d L : PTm 1) (hL : le L d ∈ theory M u) :
    le (pw r L) (span r d) ∈ theory M u :=
  close (maximal M u) (prepend hL (by simp [Uses] : Uses (theory M u) []))
    (span_bound r d L Prf.hyp0)

theorem model_fits_span (r d L E : PTm 1) (hL : le L d ∈ theory M u)
    (hE : lt E (pw r L) ∈ theory M u) : lt E (span r d) ∈ theory M u :=
  close (maximal M u) (prepend hE (prepend hL (by simp [Uses] : Uses (theory M u) [])))
    (fits_span r d L E Prf.hyp1 Prf.hyp0)

#print axioms model_quotient_bound
#print axioms model_half_bound
#print axioms model_length_bound
#print axioms model_span_bound
#print axioms model_fits_span

end LeanProofs.IPRA.Foundations.GeneratedModels
