import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistNumerator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRawProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorSplit

/-! Factor the source numerators in the monic quotient for all terms simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector scalarVector subst_scalarVector)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

/-- Supply the integral coefficients of the expansion in the scalar
field of the plan. The full source numerator only uses X, not U. -/
def numerators (p D d F R S X : PTm 1) :=
  localNumerator (Syn.shift (pw p (d+d))) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift p) (Syn.shift D) (Syn.shift d) s.length (Syn.shift X) s.scalar

def residualPlan (p D d F R S X U : PTm 1) : SourcePlan :=
  let c := localRemainder (Syn.shift (pw p (d+d))) (Syn.shift F) (Syn.shift R)
      (Syn.shift S) (Syn.shift p) (Syn.shift D) (Syn.shift d) s.length (Syn.shift X)
      (Syn.shift U) s.scalar
  {s with scalar := c}

theorem residual_fits {Δ : List (Fm PTm 1)} (b D d F R S X U : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (ok : Δ ⊢[PRAAx] s.natural.fits a b d) :
    Δ ⊢[PRAAx] (s.residualPlan a.p D d F R S X U).natural.fits a b d := by
  ipra_enter [ht] with [hp] using [subst_prime]
  have h := ok.allOpen.wk.impE ht
  exact .andI h.andE₁ (.andI (VectorJet.nat_integral _ _ hp) h.andE₂.andE₂)

theorem numerator_split {Δ : List (Fm PTm 1)} (p D d F R S X U : PTm 1)
    (hq : Δ ⊢[PRAAx] le two (pw p (d+d))) (hF : Δ ⊢[PRAAx] le one F)
    (hR : Δ ⊢[PRAAx] lt R (pw (pw p (d+d)) F)) (hD : Δ ⊢[PRAAx] le one D)
    (root : Δ ⊢[PRAAx] monicPower (pw p (d+d)) F R S X D ≐ scalarVector (pw p (d+d)) F p U) :
    let q := pw p (d+d)
    let T := monicPower q F R S X (twistHeight D)
    Δ ⊢[PRAAx] (s.residualPlan p D d F R S X U).vectorSplits p D d F
      (leftProduct q F R S T (s.numerators p D d F R S X)) := by
  intro q T
  ipra_enter [_ht] with [hq,hF,hR,hD,root] using [subst_monicPower,subst_scalarVector,pw]
  have split := twist_numerator _ _ _ _ _ _ (Syn.shift d) s.length _ _ s.scalar hq hF hR hD root
  simpa only [leftProduct,residualPlan,numerators,T,q,Syn.shift,pw,subst_ap2,PTm.subst_add,
    subst_monicPower,subst_twistHeight] using split

end SourcePlan

#print axioms SourcePlan.residual_fits
#print axioms SourcePlan.numerator_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
