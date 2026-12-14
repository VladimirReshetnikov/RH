import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGridFrequency

/-! Identify the coefficient of one weighted list at every prefactor word, before testing the total degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open private scale_by_zero from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyVector
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Even if the list degree exceeds d, a putative hit would place
one of its addresses inside the stored table. -/
theorem no_hit_overflow (d U P h v t : PTm n) (ht : Γ ⊢[PRAAx] lt t (wordLength d U))
    (large : Γ ⊢[PRAAx] lt d h) :
    Γ ⊢[PRAAx] gradedFrequency d U P h v t ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_hi] with [ht,large] using [subst_hitData,subst_wordLength]
  refine (hit_at _ _ _ _ _ _ _).eqTrans (eqb_of_ne ?_)
  ipra_enter [hit] with [ht,large]
  have small := lt_congr hit.eqSymm (.eqRefl _) ht
  exact le_lt_absurd _ (word_index_room _ _ _ _ (lt_of_le_of_lt (le_add_left _ _) small)) large

theorem coupling_frequency_miss (a : FamilyNetwork n) (b d L A J z k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (ha : Γ ⊢[PRAAx] TerminalFillingKronecker.labelRange A L a.r)
    (wz : Γ ⊢[PRAAx] word d (volume a.Q b a.m) z k)
    (wj : Γ ⊢[PRAAx] word d (volume a.Q b a.m) j d)
    (bad : Γ ⊢[PRAAx] neg (couplingTotal a.p (chosenExponents a.edges A L) J L + k ≐ d)) :
    let U := volume a.Q b a.m
    let P := couplingWords a.p d a.Q b a.m a.edges a.forward A J L
    let h := couplingTotal a.p (chosenExponents a.edges A L) J L
    Γ ⊢[PRAAx] gradedFrequency d U P h (FiniteSeries.wordIndex d U z k)
      (FiniteSeries.wordIndex d U j d) ≐ zero := by
  intro U P h
  ipra_cases (lt_or_le d h) as [large,room] with [hp,perm,ha,wz,wj,bad]
  · exact no_hit_overflow _ _ _ _ _ _ (word_index_lt _ _ _ _ wj (le_refl _)) large
  · have pure := (coupling_words a.p one zero zero zero d a.Q b a.m a.edges a.forward A J L
      a.inverse a.r hp (le_refl one) perm ha room).andE₁
    exact no_hit_off_degree _ _ _ _ _ _ _ pure wz wj bad

#print axioms no_hit_overflow
#print axioms coupling_frequency_miss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
