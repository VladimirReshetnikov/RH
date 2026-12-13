import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterCharges

/-! A simultaneous grade shift for every coordinate of the
coefficient, including monomials supported at several heights. -/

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

def outerGrade (p F S m J N U M K A B E r s t h' C j b D I : PTm n) :=
  I * outerFrameCost p F S m J N U M K A B E r s t h' C j b +
    (pw p J*D) * outerNeighborCost N M s t h' C b
ipra_subst outerGrade

private theorem price_to_grade (W D I X Y : PTm n) (hI : Γ ⊢[PRAAx] le I D)
    (pay : Γ ⊢[PRAAx] le W (X + W*Y)) :
    Γ ⊢[PRAAx] le (W*I) (I*X + (W*D)*Y) := by
  ipra_le 𝔞 I*sl pay + 𝔞 (W * Y)*sl hI

theorem outer_grade_bound (p F S m J N U M K A B E r s t h' C j b D I : PTm n)
    (hI : Γ ⊢[PRAAx] le I D)
    (pay : Γ ⊢[PRAAx] le (pw p J) (outerPrice p F S m J N U M K A B E r s t h' C j b (pw p J))) :
    Γ ⊢[PRAAx] le (pw p J * I) (outerGrade p F S m J N U M K A B E r s t h' C j b D I) :=
  price_to_grade _ _ _ _ _ hI (le_congr (.eqRefl _)
    (outer_price_split p F S m J N U M K A B E r s t h' C j b (pw p J)) pay)

theorem outer_table_grade (p F S H m J N U M K A B E r Q s a h' C j b D I l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hI : Γ ⊢[PRAAx] le I D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hh' : Γ ⊢[PRAAx] le h' N)
    (degree : Γ ⊢[PRAAx] outerDegree C N ≐ pw p (entry E a))
    (hj : Γ ⊢[PRAAx] lt j h') (hl : Γ ⊢[PRAAx] lt l F) :
    let t := entry (entry A a) s
    let V := replayTable p F S H m J U M K A B E N r
    let X := outerCoefficient p F S H C (V s) (entry (V t) h') N j m
    let g := outerGrade p F S m J N U M K A B E r s t h' C j b D I
    Γ ⊢[PRAAx] gradedEquations p (pw p J) D I g (entry X l) := by
  intro t V X g
  have test := outer_table_price p F S H m J N U M K A B E r Q s a h' C j b (pw p J)
    hp hF perm limited hs ha hh' (le_refl _) degree hj
  refine graded_at p F (pw p J) D I g X l hp hI ?_ hl
  ipra_cases test as [div,pay] with [hI]
  · exact .orI₁ div
  · exact .orI₂ (outer_grade_bound p F S m J N U M K A B E r s t h' C j b D I hI pay)

#print axioms outer_grade_bound
#print axioms outer_table_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
