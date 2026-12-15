import IPRADerivations.Algebra.FiniteSeries.CoefficientChain
import IPRADerivations.Algebra.FiniteSeries.JetMapDilation
import IPRADerivations.Algebra.FiniteSeries.UnivariateDivision

/-! # Transfer coefficient programs and index divisibility through a change of algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
theorem jet_map_sequence (φ f : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] jetMap φ N x (sequence f N y) ≐ sequence (coeffChain f φ) N (pairT y x) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetMap,subst_sequence]
  refine (jet_map_at _ _ _ _ _ hi).eqTrans ?_
  refine (congrInst2 _ (sequence_decode f hi) (.eqRefl _)).eqTrans ?_
  exact ((sequence_decode (coeffChain f φ) hi).eqTrans (coeff_chain_at _ _ _ _ _)).eqSymm

theorem index_divisible_map [CoordinateCoefficients] (φ : PTm 2) (p k D F x d A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (scal : Γ ⊢[PRAAx] homNatScale φ (pw p k) D (pw p k) F x)
    (fixed : Γ ⊢[PRAAx] jetScale (pw p k) D (succ d) one A ≐ A)
    (eq : Γ ⊢[PRAAx] jetMap φ (succ d) x A ≐ B)
    (div : Γ ⊢[PRAAx] indexDivisible p D (succ d) A) :
    Γ ⊢[PRAAx] indexDivisible p F (succ d) B := by
  have e := jet_dilation_quotient _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) fixed div
  have hit := (jet_map_congr φ _ x e).eqTrans eq
  have image := (jet_map_dilation_of_scale φ _ _ _ _ _ _ p (indexQuotient p D (succ d) A) scal).eqSymm.eqTrans hit
  ipra_rw [image.eqSymm] using [subst_indexDivisible]
  exact index_divisible_dilation _ _ _ _ _ hp hk

#print axioms jet_map_sequence
#print axioms index_divisible_map

end LeanProofs.IPRA.Algebra.FiniteSeries
