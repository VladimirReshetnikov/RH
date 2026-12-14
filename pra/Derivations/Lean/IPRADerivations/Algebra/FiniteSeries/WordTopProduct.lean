import IPRADerivations.Algebra.FiniteSeries.WordBalance
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization

/-! # The remaining scalar is one on the top block of a product

Convolution coefficients are already normalized, so scaling them
by one preserves the decoded vector itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_balance_top (q F R S d U p A B e : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (w : Γ ⊢[PRAAx] word d U e d) :
    let N := wordLength d U
    let k := wordIndex d U e d
    let Y := jetMul q F R S N A B
    Γ ⊢[PRAAx] entry (wordBalance q F d U p Y) k ≐ entry Y k := by
  intro N k Y
  have live := word_index_lt d U e d w (le_refl _)
  have deg := (word_index_read d U e d w (le_refl _)).andE₁
  refine (word_balance_at _ _ _ _ _ _ _ live).eqTrans ?_
  ipra_rw [deg,monus_self,pw_zero] using [subst_coeffScale,pw]
  refine (jet_scale_at _ _ _ _ _ _ live).eqSymm.eqTrans ?_
  exact entry_congr (jet_scale_one_product _ _ _ _ _ _ _ hq) (.eqRefl _)

#print axioms word_balance_top

end LeanProofs.IPRA.Algebra.FiniteSeries
