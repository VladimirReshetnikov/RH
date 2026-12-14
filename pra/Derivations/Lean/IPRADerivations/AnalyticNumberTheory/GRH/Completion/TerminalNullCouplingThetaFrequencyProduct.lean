import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyPairs

/-! Multiplication of homogeneous coupling tables through the original occurrence-list product. -/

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
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The mixed-radix source enumerates the P index fastest. Distribute
the factors in the reverse order and use the commutativity of multiplication. -/
theorem degree_list_product (p d U q F R S P Q V W a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetMul q F R S (wordLength d U) (degreeList d U q F P V a) (degreeList d U q F Q W b) ≐
      degreeList d U q F (product p zero zero zero P Q) (monicMul q F R S V W) (a+b) := by
  refine (jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans ?_
  unfold degreeList
  refine (FiniteSeries.eval_product _ _ _ _ _ _ _ _ _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [product_count,mul_comm (count Q) (count P)] using [subst_evalOccurrences]
  refine eval_occurrences_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_count,subst_pairData,subst_listData,subst_product,subst_monicMul]
  exact product_list_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hi

theorem packed_frequency_product (p d U q F R S P Q V W a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] homogeneous d U P a) (g : Γ ⊢[PRAAx] homogeneous d U Q b)
    (room : Γ ⊢[PRAAx] le (a+b) d) :
    let J := fun Y Z => wordTable d U q F (frequencyTable d U q F Y Z)
    Γ ⊢[PRAAx] jetMul q F R S (wordLength d U) (J P V) (J Q W) ≐
      J (product p zero zero zero P Q) (monicMul q F R S V W) := by
  have ha := le_trans (le_add_right a b) room
  have hb := le_trans (le_add_left b a) room
  refine (jet_mul_congr _ _ _ _ _ (packed_frequency _ _ _ _ _ _ _ hq h ha)
    (packed_frequency _ _ _ _ _ _ _ hq g hb)).eqTrans ?_
  refine (degree_list_product p _ _ _ _ _ _ _ _ _ _ _ _ hq hF).eqTrans ?_
  exact (packed_frequency _ _ _ _ _ _ _ hq (homogeneous_product _ _ _ _ _ _ _ _ _ _ h g room) room).eqSymm

#print axioms degree_list_product
#print axioms packed_frequency_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
