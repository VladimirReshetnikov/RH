import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleExact
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMarkedResponse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSampleProduct

/-! # A common scalar and mesh for a table of response polynomials

Only the unsigned entries of the integral branch require approximation.
Use the same addresses in the table of products. The mesh includes
the error of the imaginary unit and every product quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRightMapRank (rightMap)
open GaussianUnitProductApproximation (precision)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalMonicProductList (products products_length product_at productBudget budget_at)
open RationalMonicProductResidual (imaginaryUnit)
open SpreadCodedMatrixAlgebra (matScale_at)
open TerminalGeneratorReadback (value subst_value)
open TerminalLatticeSample (limit_at polynomial for_index)
open TerminalLatticeSource (observed imaginaryCost radius)
open TerminalLiftPayload.Family (info read)
open TerminalRateSelected (certified)
open TerminalReferenceGram (count)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t I F J m L : PTm 1) {w : PTm 1}

def unsignedCoordinates (C K : PTm 1) :=
  rightMap (integralBranch s x t) C K (count (pairedSource s x t) (slots s x t)) one

def signedLibrary := products F (scalarPolynomial s x t I J m) m L

def signedMesh (D : PTm 1) :=
  let Q := precision (TerminalLatticeSample.limit F m L) D
  imaginaryCost F J m Q + productBudget F (scalarPolynomial s x t I J m) m (radius F m) L Q

theorem signed_lookup (k : PTm 1) (hk : Γ ⊢[PRAAx] lt k (length L)) :
    Γ ⊢[PRAAx] polynomial (signedLibrary s x t I F J m L) k ≐
      signedPolynomial s x t I F J m (entry L k) := by
  have len := products_length (Γ := Γ) F (scalarPolynomial s x t I J m) m L
  exact (for_index _ _ (le_congr (.eqRefl _) len.eqSymm hk)).eqTrans (product_at _ _ _ _ _ hk)

theorem sampled_coordinates (d : Data 1) (A T U i j h u D C l k : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (square : Γ ⊢[PRAAx] imaginaryUnit F J m)
    (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (signedMesh s x t I F J m L D) u)
    (gen : Γ ⊢[PRAAx] d.generator ≐ observed F m u)
    (hi : Γ ⊢[PRAAx] lt i m) (hl : Γ ⊢[PRAAx] lt l d.coordinates)
    (hk : Γ ⊢[PRAAx] lt k (length L))
    (near : Γ ⊢[PRAAx] distanceBounded (value (entry L k) m (entry d.generator i))
      (cell (unsignedCoordinates s x t C d.coordinates) l zero) one (precision (TerminalLatticeSample.limit F m L) D)) :
    let ε := read (signReader J m) i j h U (info d A T (var 0))
    Γ ⊢[PRAAx] distanceBounded (value (polynomial (signedLibrary s x t I F J m L) k) m (entry d.generator i))
      (cell (branchCoordinates s x t I ε C d.coordinates one) l zero) one D := by
  intro ε
  have cap := limit_at F m L k (lt_of_lt_of_le hk (le_succ_self _))
  have cost := budget_at F (scalarPolynomial s x t I J m) m (radius F m) L (precision (TerminalLatticeSample.limit F m L) D) k hk
  have result := sampled_product s x t I F J m (entry L k) d A T U i j h u _ D _ srcF srcG six large
    orig cert hm rank square hd cap (le_trans (le_add_right _ _) hu)
    (le_trans cost (le_trans (le_add_left _ _) hu)) gen hi near
  ipra_rw [signed_lookup s x t I F J m L k hk] using [subst_value]
  exact distance_congr (.eqRefl _) (matScale_at _ _ _ _ _ _ hl (le_refl one)).eqSymm
    (.eqRefl _) (.eqRefl _) result

#print axioms signed_lookup
#print axioms sampled_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
