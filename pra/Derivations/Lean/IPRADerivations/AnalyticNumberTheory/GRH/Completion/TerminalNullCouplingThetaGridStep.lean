import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelectedWords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLambdaProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGridExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyProduct

/-! Track the graded source list, common lambda product and total degree at each prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

/-- A fixed choice of two digit lists has one product for each prefix.
L is the full length. Only the first i entries are used. -/
def prefixList (p d Q b m E T Λ q F R S L A J i : PTm n) :=
  let P := LiftSubst.blocks p zero zero zero J (selectedWords p d Q b m E T A L) i
  let V := lambdaProduct q F R S Λ A J i
  let h := couplingTotal p (chosenExponents E A L) J i
  degreeList d (volume Q b m) q F P V h
ipra_subst prefixList [subst_degreeList,subst_volume,LiftSubst.subst_blocks,subst_selectedWords,
  subst_lambdaProduct,subst_couplingTotal,subst_chosenExponents]

theorem prefix_list_succ (p d Q b m E T Λ q F R S L A J i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i L) :
    let U := volume Q b m
    let a := entry A i
    let j := entry J i
    let H := poweredGammaWords p d Q b m (entry T a) (entry E a) j
    let Z := entry (entry Λ a) j
    let P := prefixList p d Q b m E T Λ q F R S L A J
    Γ ⊢[PRAAx] P (succ i) ≐ jetMul q F R S (wordLength d U) (P i)
      (degreeList d U q F H Z (couplingDegree p (entry E a) j)) := by
  let Y := selectedWords p d Q b m E T A L
  let P := LiftSubst.blocks p zero zero zero J Y i
  let V := lambdaProduct q F R S Λ A J i
  let D := couplingTotal p (chosenExponents E A L) J i
  let a := entry A i
  let j := entry J i
  let H := poweredGammaWords p d Q b m (entry T a) (entry E a) j
  let Z := entry (entry Λ a) j
  have stepP : Γ ⊢[PRAAx] LiftSubst.blocks p zero zero zero J Y (succ i) ≐
      product p zero zero zero P H := by
    refine (block_expansion_succ _ _ _ _ _ _ _ _).eqTrans ?_
    unfold H poweredGammaWords Y
    ipra_rw [selected_words_at p d Q b m E T A L i hi] using [subst_product,subst_power]
  have stepD : Γ ⊢[PRAAx] couplingTotal p (chosenExponents E A L) J (succ i) ≐
      D + couplingDegree p (entry E a) j := by
    refine (coupling_total_succ _ _ _ _).eqTrans (congrAdd (.eqRefl _) ?_)
    ipra_rw [chosen_exponents_at E A L i hi] using [subst_couplingDegree]
  refine Prf.eqTrans ?_ (degree_list_product p d (volume Q b m) q F R S P H V Z D
    (couplingDegree p (entry E a) j) hq hF).eqSymm
  dsimp only [prefixList,V,Z,j,a,Y]
  ipra_congr (degreeList (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl d,.eqRefl (volume Q b m),.eqRefl q,.eqRefl F,stepP,
      lambda_succ q F R S Λ A J i,stepD] using [subst_degreeList]

#print axioms prefix_list_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
