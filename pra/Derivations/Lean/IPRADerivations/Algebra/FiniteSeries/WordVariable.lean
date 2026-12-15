import IPRADerivations.Foundations.KroneckerLetters
import IPRADerivations.Algebra.FiniteSeries.EvaluationEntry
import IPRADerivations.Algebra.FiniteSeries.HomogeneousForms
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.UnitReduction

/-! # Recover a coefficient by evaluation at one packed variable

The address of its j-th power has total degree j and low part j
times the radix power of the chosen variable. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word_letter letter_power_degree)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordVariable (q F R S d L u : PTm n) :=
  jetMonomial q F (wordLength d L) (wordIndex d L (pw (succ d) u) one) (coeffUnit q F R S)
omit [Coefficients] in
ipra_subst wordVariable [subst_jetMonomial,subst_wordLength,subst_wordIndex,subst_coeffUnit,pw]

theorem word_variable_linear (q F R S d L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    let Z := wordVariable q F R S d L u
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z ⋏
      wordHomogeneous q F d L one Z := by
  have valid := Prf.impI (word_letter d L u .hyp0 hu.wk)
  exact .andI (word_monomial_support _ _ _ _ _ _ _ valid)
    (word_monomial_homogeneous _ _ _ _ _ _ _ valid)

theorem eval_word_variable [UnitReduction] (q F R S d L u A j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hu : Γ ⊢[PRAAx] lt u L) (hj : Γ ⊢[PRAAx] le j d)
    (fixed : Γ ⊢[PRAAx] jetScale q F (succ d) one A ≐ A) :
    let Z := wordVariable q F R S d L u
    let i := wordIndex d L (j * pw (succ d) u) j
    Γ ⊢[PRAAx] entry (evalJet q F R S d (wordLength d L) Z A) i ≐ entry A j := by
  intro Z i
  have form := word_variable_linear q F R S d L u hu
  have word := letter_power_degree d L u j hu hj
  have hi := word_index_lt _ _ _ _ word hj
  have deg := (word_index_read _ _ _ _ word hj).andE₁
  have pos := le_trans Common.one_le_two hq
  refine (eval_jet_linear_entry _ _ _ _ _ _ _ _ _ hq hF hR form.andE₁ form.andE₂ hi).eqTrans ?_
  ipra_rw [deg] using [subst_coeffMul,subst_entry,subst_jetPower]
  have addr : Γ ⊢[PRAAx] wordIndex d L (pw (succ d) u) one * j ≐ i := by
    unfold i wordIndex
    ipra_ring
  have pow := jet_monomial_power q F R S (wordLength d L) (wordIndex d L (pw (succ d) u) one)
    (coeffUnit q F R S) j pos
  have hit := (entry_congr pow (.eqRefl i)).eqTrans
    ((jet_monomial_hit _ _ _ _ _ _ hi addr).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR))
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) hit).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (UnitReduction.unit_action _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_scale_at _ _ _ _ _ _ (Common.lt_succ_of_le hj)).eqSymm.eqTrans (entry_congr fixed (.eqRefl j))

#print axioms word_variable_linear
#print axioms eval_word_variable

end LeanProofs.IPRA.Algebra.FiniteSeries
