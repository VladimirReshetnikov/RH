import IPRADerivations.Algebra.FiniteSeries.WordExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCouplingTransfer

/-! Enumerate the edge and power choices in every power of the coupling exponent. -/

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
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Product indexed by the ordered words J (powers) and A (edge labels). -/
def xiProduct (p d Q b m E T Λ q F R S r L J A : PTm n) :=
  let U := volume Q b m
  let x := xiWordData p d Q b m E T Λ q F r
  jetProduct (choiceBody (FiniteSeries.rowChoice xiEdgeBody)) q F R S (wordLength d U) L
    (choiceData r A (rowChoiceData d U q F d J x))
ipra_subst xiProduct [subst_volume,subst_xiWordData,subst_jetProduct,subst_wordLength,
  subst_choiceData,subst_rowChoiceData]

theorem xi_factor_at (p d Q b m E T Λ q F r J A i : PTm n) :
    let U := volume Q b m
    let x := xiWordData p d Q b m E T Λ q F r
    let j := digit d J i
    let a := digit r A i
    Γ ⊢[PRAAx] inst2 (choiceBody (FiniteSeries.rowChoice xiEdgeBody)) i
      (choiceData r A (rowChoiceData d U q F d J x)) ≐
      wordTable d U q F (couplingAtom p d Q b m (entry T a) (entry E a) j q F
        (entry (entry Λ a) j)) := by
  refine (row_factor_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [xi_edge_at] using [subst_wordTable]

theorem xi_product_at (p d Q b m E T Λ q F R S r L J A : PTm n) :
    let U := volume Q b m
    let x := xiWordData p d Q b m E T Λ q F r
    Γ ⊢[PRAAx] inst2 (FiniteSeries.tupleBody (FiniteSeries.rowChoice xiEdgeBody)) A
      (FiniteSeries.tupleData q F R S (wordLength d U) L r (rowChoiceData d U q F d J x)) ≐
      xiProduct p d Q b m E T Λ q F R S r L J A :=
  FiniteSeries.tuple_at _ _ _ _ _ _ _ _ _ _

theorem xi_words_grid (p d Q b m E T Λ q F R S r L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := volume Q b m
    let N := wordLength d U
    let x := xiWordData p d Q b m E T Λ q F r
    let C := xiWords p d Q b m E T Λ q F r
    Γ ⊢[PRAAx] jetPower q F R S N (wordTable d U q F C) L ≐
      jetSum (gridBody xiEdgeBody) q F N (pw d L) (gridData d U q F R S L d r x) := by
  refine word_grid_expansion _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [_hj] using [subst_volume,subst_xiWordData]
  exact xi_power_at _ _ _ _ _ _ _ _ _ _ _ _

theorem coupling_grid (a : FamilyNetwork n) (b d Λ q F R S L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := volume a.Q b a.m
    let N := wordLength d U
    let x := xiWordData a.p d a.Q b a.m a.edges a.forward Λ q F a.r
    Γ ⊢[PRAAx] jetPower q F R S N (wordTable d U q F (couplingExponent a b d q F Λ)) L ≐
      jetSum (gridBody xiEdgeBody) q F N (pw d L) (gridData d U q F R S L d a.r x) :=
  xi_words_grid _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR

#print axioms xi_factor_at
#print axioms xi_product_at
#print axioms xi_words_grid
#print axioms coupling_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
