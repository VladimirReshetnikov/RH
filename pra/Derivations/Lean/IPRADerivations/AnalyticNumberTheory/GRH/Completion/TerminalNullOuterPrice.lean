import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterNetwork

/-! The source price adds the contributions of all rows at all
heights. The partner row is counted once. These formulas do not
require extracting an exceptional height from the exponent table. -/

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
open TerminalNullChoice (neighborCharge subst_neighborCharge)

def sourceHeightPrice (p F S m J N U M K A B E r s t C I R h : PTm n) :=
  let x := siteAt U M K A B E r s
  let y := siteAt U M K A B E r t
  monomialPrice (entry C h) h (x.priceWord p F S m J N h) (R * neighborCharge x.mark y.mark I h)
ipra_subst sourceHeightPrice [siteAt,Site.priceWord,Site.tests,Site.fees,Site.columns,
  subst_monomialPrice,subst_commonCosts,subst_formTable,subst_packet,subst_neighborCharge,
  subst_matrix,subst_edgePrices,subst_rightFactor,subst_oppositeList,
  subst_incidentFlags,subst_incidentExponents,subst_entry]

def sourceHeightData (p F S m J N U M K A B E r s t C I R : PTm n) :=
  pairT (networkData p F S m J U M K A B E N r) (pairT (pairT s t) (pairT C (pairT I R)))
ipra_subst sourceHeightData

def sourceHeightBody : PTm 2 :=
  let data := fstT (var 1)
  let z := fstT data
  let w := sndT data
  let p := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  let a := sndT (var 1)
  let ir := sndT (sndT a)
  sourceHeightPrice (fstT p) (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT p)
    (sndT e) (sndT (sndT w)) (fstT b) (sndT b) (fstT c) (sndT c) (fstT e) (sndT (sndT (sndT z)))
    (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (fstT ir) (sndT ir) (succ (var 0))

theorem source_height_body_at (p F S m J N U M K A B E r s t C I R i : PTm n) :
    Γ ⊢[PRAAx] inst2 sourceHeightBody i (sourceHeightData p F S m J N U M K A B E r s t C I R) ≐
      sourceHeightPrice p F S m J N U M K A B E r s t C I R (succ i) := by
  ipra_eval [sourceHeightBody,sourceHeightData,networkData,siteData,subst_sourceHeightPrice]

def outerPrice (p F S m J N U M K A B E r s t h' C j I R : PTm n) :=
  let x := siteAt U M K A B E r s
  let y := siteAt U M K A B E r t
  ap2 (sumF sourceHeightBody) N (sourceHeightData p F S m J N U M K A B E r s t C I R) +
    (y.cost p F S m J N h' j + R * neighborCharge y.mark x.mark I h')
ipra_subst outerPrice [siteAt,Site.cost,Site.tests,Site.fees,Site.columns,
  subst_sourceHeightData,subst_rowPrice,subst_neighborCharge,subst_matrix,subst_edgePrices,
  subst_rightFactor,subst_oppositeList,subst_incidentFlags,subst_incidentExponents,subst_entry]

theorem outer_price_includes (p F S m J N U M K A B E r s t h' C i j I R : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let x := siteAt U M K A B E r s
    let y := siteAt U M K A B E r t
    let h := succ i
    Γ ⊢[PRAAx] le (x.couplingPrice y p F S m J N h h' (entry C h) j I R)
      (outerPrice p F S m J N U M K A B E r s t h' C j I R) := by
  intro x y h
  refine add_le_add₂ ?_ (le_refl _)
  exact le_congr (source_height_body_at p F S m J N U M K A B E r s t C I R i) (.eqRefl _)
    (term_le_sum sourceHeightBody hi)

theorem outer_table_price (p F S H m J N U M K A B E r Q s a h' C j I R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hh' : Γ ⊢[PRAAx] le h' N)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (degree : Γ ⊢[PRAAx] outerDegree C N ≐ pw p (entry E a))
    (hj : Γ ⊢[PRAAx] lt j h') :
    let t := entry (entry A a) s
    let V := replayTable p F S H m J U M K A B E N r
    Γ ⊢[PRAAx] multiple p F (outerCoefficient p F S H C (V s) (entry (V t) h') N j m) ⋎
      le (pw p J) (outerPrice p F S m J N U M K A B E r s t h' C j I R) := by
  intro t V
  have d := outer_table_split p F S H m J N U M K A B E r Q s a h' C j I R
    hp hF perm limited hs ha hh' hr degree hj
  ipra_cases d as [div,b]
  · exact .orI₁ div
  · exact .orI₂ (le_trans b.andE₂
      (outer_price_includes p F S m J N U M K A B E r s t h' C _ j I R b.andE₁.andE₁))

#print axioms source_height_body_at
#print axioms outer_price_includes
#print axioms outer_table_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
