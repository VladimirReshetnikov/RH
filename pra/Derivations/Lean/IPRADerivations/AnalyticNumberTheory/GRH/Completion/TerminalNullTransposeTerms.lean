import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeProduct

/-! Inversion of retained permutation ranks preserves the residue
sign and identifies the entire lifted Leibniz product under transpose. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse
  (inverse subst_inverse inverseRank rank_transport)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverseParity (inverse_parity)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (reader subst_data)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (horizon subst_horizon permutationBit subst_permutationBit count parity subst_parity
    retained_bound retained_valid checker_reflection)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)
open HeckeColengthResidueDeterminant (factorBody factorData subst_factorData signTerm)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem transpose_factors (p F S H A B h w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (t : Γ ⊢[PRAAx] transposed A B h) (hw : Γ ⊢[PRAAx] lt w (horizon h))
    (ok : Γ ⊢[PRAAx] permutationBit h w ≐ one) :
    Γ ⊢[PRAAx] liftedProduct factorBody p F S H h (factorData A h w) ≐
      liftedProduct factorBody p F S H h (factorData B h (inverse h w)) := by
  refine .eqTrans ?_ (lifted_product_permutation factorBody p F S H h w
    (factorData B h (inverse h w)) hp hF hw ok)
  apply product_fold_congr_bounded factorBody (reader factorBody)
  ipra_enter [hj] with [t,hw,ok] using [subst_transposed,subst_factorData,subst_inverse,
    subst_horizon,subst_permutationBit,subst_data]
  exact transpose_factor _ _ _ _ _ t hw ok hj

theorem lift_term_transpose (p F S H A B h s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (t : Γ ⊢[PRAAx] transposed A B h) (hs : Γ ⊢[PRAAx] lt s (count h)) :
    Γ ⊢[PRAAx] liftTerm p F S H A h s ≐ liftTerm p F S H B h (inverseRank h s) := by
  let w := wordCode h s
  have hw : Γ ⊢[PRAAx] lt w (horizon h) := retained_bound h s hs
  have ok : Γ ⊢[PRAAx] permutationBit h w ≐ one :=
    (checker_reflection _ _).iffMpr (retained_valid h s hs)
  have code : Γ ⊢[PRAAx] inverse h w ≐ wordCode h (inverseRank h s) := (rank_transport h s hs).andE₂.eqSymm
  refine (transpose_factors p F S H A B h w hp hF t hw ok).eqTrans ?_
  refine lifted_product_data_congr factorBody p F S H h
    (x := factorData B h (inverse h w)) (y := factorData B h (wordCode h (inverseRank h s))) ?_
  ipra_congr (factorData (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl B,.eqRefl h,code]

theorem sign_term_inverse (q h s : PTm n) (hs : Γ ⊢[PRAAx] lt s (count h)) :
    Γ ⊢[PRAAx] signTerm q h s ≐ signTerm q h (inverseRank h s) := by
  let w := wordCode h s
  have hw : Γ ⊢[PRAAx] lt w (horizon h) := retained_bound h s hs
  have ok : Γ ⊢[PRAAx] permutationBit h w ≐ one :=
    (checker_reflection _ _).iffMpr (retained_valid h s hs)
  have code : Γ ⊢[PRAAx] inverse h w ≐ wordCode h (inverseRank h s) := (rank_transport h s hs).andE₂.eqSymm
  have keep : Γ ⊢[PRAAx] parity h w ≐ parity h (wordCode h (inverseRank h s)) := by
    refine (inverse_parity h w hw ok).eqSymm.eqTrans ?_
    ipra_congr (parity (var 0) (var 1) : PTm 2) with [.eqRefl h,code]
  change Γ ⊢[PRAAx] sel (parity h w) (monus q one) one ≐
    sel (parity h (wordCode h (inverseRank h s))) (monus q one) one
  ipra_congr (sel (var 0) (monus (var 1) one) one : PTm 2) with [keep,.eqRefl q]

#print axioms lift_term_transpose
#print axioms sign_term_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
