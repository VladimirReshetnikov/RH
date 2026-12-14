import IPRADerivations.Algebra.FiniteSeries.GapTerm

/-! # A finite sum of Frobenius gaps on one series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- E contains the gaps. Row i of Λ supplies the coefficients for gap Eᵢ. -/
def gapData (p F R S N A E Λ r : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT N A) (pairT (pairT E Λ) r))
omit [Coefficients] in
ipra_subst gapData

def gapEdge : PTm 2 :=
  let x := sndT (var 1)
  let j := fstT (var 1)
  let i := var 0
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let g := fstT (sndT (sndT x))
  gapTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (entry (fstT g) i) j
    (coeffScale (fstT a) (sndT a) one (entry (entry (sndT g) i) j))

theorem gap_edge_at (p F R S N A E Λ r j i : PTm n) :
    Γ ⊢[PRAAx] inst2 gapEdge i (pairT j (gapData p F R S N A E Λ r)) ≐
      gapTerm p F R S N A (entry E i) j (coeffScale p F one (entry (entry Λ i) j)) := by
  ipra_eval [gapEdge,gapData,subst_gapTerm,subst_coeffScale,subst_entry]

def gapSeriesRow (p F R S N A E Λ r j : PTm n) :=
  jetSum gapEdge p F N r (pairT j (gapData p F R S N A E Λ r))
omit [Coefficients] in
ipra_subst gapSeriesRow [subst_jetSum,subst_gapData]

def gapIndex : PTm 2 :=
  let a := fstT (fstT (var 1))
  let y := sndT (var 1)
  jetSum gapEdge (fstT a) (sndT a) (fstT (fstT y)) (sndT (sndT y)) (pairT (var 0) (var 1))

theorem gap_index_at (p F R S N A E Λ r j : PTm n) :
    Γ ⊢[PRAAx] inst2 gapIndex j (gapData p F R S N A E Λ r) ≐
      gapSeriesRow p F R S N A E Λ r j := by
  unfold gapSeriesRow
  ipra_eval [gapIndex,gapData,subst_jetSum]

/-- For each i < r and j < d take the term at (p^Eᵢ + 1)p^j.
Coincident degrees contribute all their coefficients. -/
def gapSeries (p F R S N A E Λ r d : PTm n) :=
  jetSum gapIndex p F N d (gapData p F R S N A E Λ r)
omit [Coefficients] in
ipra_subst gapSeries [subst_jetSum,subst_gapData]

#print axioms gap_edge_at
#print axioms gap_index_at

end LeanProofs.IPRA.Algebra.FiniteSeries
