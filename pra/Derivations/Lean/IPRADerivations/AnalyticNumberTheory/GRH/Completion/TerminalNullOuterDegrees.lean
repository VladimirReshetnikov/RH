import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayNetwork

/-! Group the source exponents by height. Table row h stores the h
exponents of the variables at height h, for 1 ≤ h ≤ N. The degree
vector omits row zero and therefore uses index h − 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def heightDegreeBody : PTm 2 :=
  totalDegree (entry (var 1) (succ (var 0))) (succ (var 0))

def heightDegrees (C N : PTm n) := sequence heightDegreeBody N C
ipra_subst heightDegrees

theorem height_degree_at (C N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (heightDegrees C N) i ≐ totalDegree (entry C (succ i)) (succ i) := by
  refine (sequence_decode heightDegreeBody hi).eqTrans ?_
  ipra_eval [heightDegreeBody,totalDegree,subst_entry]

def outerDegree (C N : PTm n) := totalDegree (heightDegrees C N) N
ipra_subst outerDegree [totalDegree]

def outerIndex (C N : PTm n) := lastPositive (heightDegrees C N) N
ipra_subst outerIndex

theorem outer_height_split (p e C N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] outerDegree C N ≐ pw p e) :
    let i := outerIndex C N
    let D := heightDegrees C N
    Γ ⊢[PRAAx] dvd p (multinomial D N) ⋎ (pureAt D N (pw p e) i ⋏
      multinomial D N ≐ one ⋏ totalDegree (entry C (succ i)) (succ i) ≐ pw p e) := by
  intro i D
  ipra_cases (multinomial_dichotomy p e D N hp degree) as [div,pure]
  · exact .orI₁ div
  · exact .orI₂ (.andI pure.andE₁ (.andI pure.andE₂
      ((height_degree_at C N i pure.andE₁.andE₁).eqSymm.eqTrans pure.andE₁.andE₂.andE₁)))

theorem pure_other_height_zero (C N t i j k : PTm n)
    (h : Γ ⊢[PRAAx] pureAt (heightDegrees C N) N t i)
    (hj : Γ ⊢[PRAAx] lt j N) (ne : Γ ⊢[PRAAx] neg (j ≐ i))
    (hk : Γ ⊢[PRAAx] lt k (succ j)) :
    Γ ⊢[PRAAx] entry (entry C (succ j)) k ≐ zero := by
  have z := (height_degree_at _ _ _ hj).eqSymm.eqTrans (pure_other _ _ _ _ _ h hj ne)
  exact le_antisymm (le_congr (.eqRefl _) z (coordinate_bound _ _ _ hk)) (zero_le _)

#print axioms height_degree_at
#print axioms outer_height_split
#print axioms pure_other_height_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
