import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandTranslate

/-! Realize the joined vector as a product in the lifted algebra. The upper factor can use any internal program representing spaced basis vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem join_product (w f : PTm 2) (p F S H W L A x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (fit : Γ ⊢[PRAAx] le (W*L) F)
    (hf : Γ ⊢[PRAAx] spaced f F W L x) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] liftMul p F S H (band q F W A zero) (weightedVector w f q F L x) ≐
      joinBands w q F W L A x := by
  intro q
  refine lift_weighted _ _ _ _ _ _ _ _ _ _ _ _ hp hF ?_
  dsimp only [q]
  ipra_enter [hj] with [hp,hF,fit,hf] using [Fermat.subst_prime,subst_spaced,subst_band,subst_joinData]
  ipra_scope j sh Δ shifting [p,F,S,H,W,L,A,x]
  let Q := pw p' (succ H')
  refine .andI (join_weight w Q F' W' A' x' j).eqSymm ?_
  refine (lift_comm _ _ _ _ _ _ hp hF).eqTrans ?_
  refine (product_congr _ _ _ (spaced_at f _ _ _ _ _ hf hj) (.eqRefl _)).eqTrans ?_
  have room := le_congr (mul_succ W' j) (.eqRefl _) (le_trans (mul_le_mul_left W' hj) fit)
  exact (lift_band _ _ _ _ _ _ _ hp hF room).eqTrans (join_band Q F' W' A' x' j).eqSymm

#print axioms join_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
