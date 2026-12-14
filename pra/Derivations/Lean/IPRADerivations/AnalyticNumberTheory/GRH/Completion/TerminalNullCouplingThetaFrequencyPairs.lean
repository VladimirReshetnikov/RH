import IPRADerivations.Algebra.FiniteSeries.OccurrenceScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyPacked

/-! Match the multiplicity list of a coupling product with its ordered Cartesian product.
The first factor of the source list is the fast index. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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

theorem product_address_at (p d U q F R S P Q V W a b t : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (count P * count Q)) :
    let x := listData d U q F P V a
    let y := listData d U q F Q W b
    let z := listData d U q F (product p zero zero zero P Q) (monicMul q F R S V W) (a+b)
    Γ ⊢[PRAAx] inst2 (pairAddress degreeAddress degreeAddress) t
        (FiniteSeries.pairData q F R S (count P) y x) ≐ inst2 degreeAddress t z := by
  intro x y z
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) ht))
  have pair := div_mod_at (x := t) pos
  have sel := Division.quo_lt_of_lt_mul pos ht
  have val := product_exponent p zero zero zero P Q _ _ pair.andE₂ sel
  have addr := (congrAdd (degree_address_at (Γ := Γ) d U q F Q W b (quo t (count P)))
    (degree_address_at d U q F P V a (rem t (count P)))).eqTrans (word_index_add _ _ _ _ _ _)
  refine (pair_address_at _ _ _ _ _ _ _ _ _ _).eqTrans (addr.eqTrans ?_)
  refine Prf.eqTrans ?_ (degree_address_at _ _ _ _ _ _ _ _).eqSymm
  have read : Γ ⊢[PRAAx] exponent (product p zero zero zero P Q) t ≐
      exponent Q (quo t (count P)) + exponent P (rem t (count P)) := by
    refine Prf.eqTrans ?_ val
    ipra_congr (exponent (var 0) (var 1) : PTm 2) with [.eqRefl _,pair.andE₁] using [subst_exponent]
  ipra_rw [read,add_comm a b] using [subst_wordIndex]

theorem product_list_pair (p d U q F R S P Q V W a b t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (ht : Γ ⊢[PRAAx] lt t (count P * count Q)) :
    let x := listData d U q F P V a
    let y := listData d U q F Q W b
    let z := listData d U q F (product p zero zero zero P Q) (monicMul q F R S V W) (a+b)
    let w := FiniteSeries.pairData q F R S (count P) y x
    Γ ⊢[PRAAx] (inst2 (pairAddress degreeAddress degreeAddress) t w ≐ inst2 degreeAddress t z) ⋏
      (inst2 (pairCoeff listVector listVector) t w ≐ inst2 listVector t z) := by
  refine .andI (product_address_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht) ?_
  refine Prf.eqTrans ?_ (list_vector_at _ _ _ _ _ _ _ _).eqSymm
  exact pair_coeff_normalized _ _ _ _ _ _ _ _ _ _ _ _ hq hF
    (list_vector_at _ _ _ _ _ _ _ _) (list_vector_at _ _ _ _ _ _ _ _)

#print axioms product_address_at
#print axioms product_list_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
