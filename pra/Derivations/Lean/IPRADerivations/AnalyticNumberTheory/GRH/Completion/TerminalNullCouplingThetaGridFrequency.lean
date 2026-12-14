import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGridProduct

/-! For each ordered pair of words, read its exact source frequency table or discard the entire term. -/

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
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem xi_product_frequency (p d Q b m E T B Λ q F R S r L J A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] lt A (pw r L)) :
    let u := digitRows r L A
    let v := digitRows d L J
    let U := volume Q b m
    let P := couplingWords p d Q b m E T u v L
    let V := lambdaProduct q F R S Λ u v L
    let h := couplingTotal p (chosenExponents E u L) v L
    let Z := xiProduct p d Q b m E T Λ q F R S r L J A
    Γ ⊢[PRAAx] (le h d ⟶ Z ≐ wordTable d U q F (frequencyTable d U q F P V)) ⋏
      (lt d h ⟶ Z ≐ jetZero q F (wordLength d U)) := by
  intro u v U P V h Z
  have e := xi_product_list p d Q b m E T B Λ q F R S r L J A hp perm hq hF hR ha
  have pos := le_trans Common.one_le_two hq
  refine .andI (.impI (e.wk.eqTrans ?_)) (.impI (e.wk.eqTrans ?_))
  · have room : le h d :: Γ ⊢[PRAAx] le h d := .hyp0
    have pure := (coupling_words p F R S zero d Q b m E T u v L B r
      hp.wk hF.wk perm.wk (list_labels _ _ _ ha.wk) room).andE₁
    exact (packed_frequency _ _ _ _ _ _ _ pos.wk pure Prf.hyp0).eqSymm
  · exact degree_list_overflow _ _ _ _ _ _ _ pos.wk Prf.hyp0

#print axioms xi_product_frequency

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
