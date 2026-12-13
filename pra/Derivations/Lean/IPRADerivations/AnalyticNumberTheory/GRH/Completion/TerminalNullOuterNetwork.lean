import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterCoefficient

/-! An exponent table can use many heights. If the full
coefficient survives modulo p, one source height carries the whole
prime-power degree, and its actual coupling pays the edge. -/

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

theorem outer_table_split (p F S H m J N U M K A B E r Q s a h' C j I R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hh' : Γ ⊢[PRAAx] le h' N)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (degree : Γ ⊢[PRAAx] outerDegree C N ≐ pw p (entry E a))
    (hj : Γ ⊢[PRAAx] lt j h') :
    let t := entry (entry A a) s
    let x := siteAt U M K A B E r s
    let y := siteAt U M K A B E r t
    let V := replayTable p F S H m J U M K A B E N r
    let i := outerIndex C N
    let h := succ i
    Γ ⊢[PRAAx] multiple p F (outerCoefficient p F S H C (V s) (entry (V t) h') N j m) ⋎
      (pureAt (heightDegrees C N) N (pw p (entry E a)) i ⋏
        le (pw p J) (x.couplingPrice y p F S m J N h h' (entry C h) j I R)) := by
  intro t x y V i h
  ipra_cases (outer_height_split p (entry E a) C N hp degree) as [mixed,pure]
    with [hp,hF,perm,limited,hs,ha,hh',hr,degree,hj]
  · exact .orI₁ (outer_coefficient_mixed _ _ _ _ _ _ _ _ _ _ hp mixed)
  · have d := table_coefficient_price p F S H m J N U M K A B E r Q s a h h' (entry C h) j I R
      hp hF perm limited hs ha pure.andE₁.andE₁ hh' hr pure.andE₂.andE₂ hj
    have eq := outer_coefficient_pure p F S H (entry E a) C (V s) (entry (V t) h') N i j m
      hp degree pure.andE₁ pure.andE₂.andE₁
    ipra_cases d as [div,price] with [pure,eq]
    · refine .orI₁ ?_
      ipra_rw [eq] using [subst_multiple]
      exact div
    · exact .orI₂ (.andI pure.andE₁ price)

#print axioms outer_table_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
