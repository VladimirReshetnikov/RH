import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveAssociate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordList

/-! When degrees fit the radix, the two ways to evaluate a pair of terms agree at its product index.
The source stores only the exponents of interest. Its vector parameters
can be fixed independently of the algebra used for evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_product_term (p F S H X d U P Q a b i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] homogeneous d U P a) (g : Γ ⊢[PRAAx] homogeneous d U Q b)
    (room : Γ ⊢[PRAAx] le (a+b) d)
    (hi : Γ ⊢[PRAAx] lt i (count P)) (hj : Γ ⊢[PRAAx] lt j (count Q))
    (F₀ : PTm n := F) (S₀ : PTm n := S) (H₀ : PTm n := H) :
    let A := wordList p F S H X d U P
    let B := wordList p F S H X d U Q
    Γ ⊢[PRAAx] term (wordList p F S H X d U (product p F₀ S₀ H₀ P Q)) (count P*j+i) ≐
      term (product p F S H A B) (count P*j+i) := by
  intro A B
  have e := word_at _ _ _ _ _ h hi
  have f := word_at _ _ _ _ _ g hj
  have hA := word_count (Γ := Γ) p F S H X d U P
  have hB := word_count (Γ := Γ) p F S H X d U Q
  have hit := lt_congr (congrAdd (mul_comm _ _) (.eqRefl i)) (mul_comm _ _) (Order.mul_add_lt_mul hj hi)
  have index := lt_congr (.eqRefl _) (product_count p F₀ S₀ H₀ P Q).eqSymm hit
  have address := SlotEvaluation.addresses p F S H X d U _ _ _ _ hp hF f.andE₁ e.andE₁
    (le_congr (((congrAdd f.andE₂ e.andE₂).eqTrans (add_comm _ _)).eqSymm) (.eqRefl _) room)
  refine (word_term _ _ _ _ _ _ _ _ _ index).eqTrans ?_
  have read := product_term p F S H A B i j (lt_congr (.eqRefl _) hA.eqSymm hi)
    (lt_congr (.eqRefl _) hB.eqSymm hj)
  ipra_rw [hA] at read using [subst_term]
  refine Prf.eqTrans ?_ read.eqSymm
  refine Common.congrPairT ?_ ?_
  · ipra_rw [word_exponent _ _ _ _ _ _ _ _ _ hj,word_exponent _ _ _ _ _ _ _ _ _ hi,zero_add]
  · exact (SlotEvaluation.term_congr _ _ _ _ _ _ _ (product_exponent _ _ _ _ _ _ _ _ hi hj)).eqTrans
      (address.eqTrans (product_congr _ _ _ (word_vector _ _ _ _ _ _ _ _ _ hj).eqSymm
        (word_vector _ _ _ _ _ _ _ _ _ hi).eqSymm))

#print axioms word_product_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
