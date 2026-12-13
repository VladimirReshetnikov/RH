import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotVector
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

/-! Move multiplication inside a weighted sum in the lifted algebra, with the modulus and width written as the actual prime power and degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicWeightedProduct (monic_raw_product_weighted)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedProducts (subst_productTable)
open HeckeColengthPackedMinor (width modulus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_comm (p F S H A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H A B ≐ liftMul p F S H B A :=
  monic_raw_product_vector_comm _ F (prescribedMonicWord p (succ H) F) S A B
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)) hF

theorem lift_weighted (w f v g : PTm 2) (p F S H A N x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 w (var 0) (Syn.shift x) ≐ inst2 v (var 0) (Syn.shift y)) ⋏
      (liftMul (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y)))) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] liftMul p F S H A (weightedVector w f q F N x) ≐
      weightedVector v g q F N y := by
  intro q
  let P := liftPacket p F S H
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have flds := lift_fields (Γ := Γ) p F S H
  have eq (a b : PTm 2) (z : PTm n) :
      Γ ⊢[PRAAx] weightedVector a b (modulus P) (width P) N z ≐ weightedVector a b q F N z := by
    ipra_rw [flds.andE₁,flds.andE₂] using [subst_weightedVector]
  refine (product_congr _ _ _ (.eqRefl A) (eq w f x).eqSymm).eqTrans ?_
  refine .eqTrans ?_ (eq v g y)
  apply monic_raw_product_weighted w f v g q F (prescribedMonicWord p (succ H) F) S A N x y hq hF
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
    (inst2 w (var 0) (Syn.shift x) ≐ inst2 v (var 0) (Syn.shift y)) ⋏
    (HeckeColengthResidueAlgebra.productVector (Syn.shift (modulus (liftPacket p F S H)))
      (Syn.shift (HeckeColengthPackedProducts.productTable (liftPacket p F S H) (liftTensor p F H)))
      (Syn.shift (width (liftPacket p F S H))) (Syn.shift A)
      (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y)))
  simpa only [Syn.shift,liftMul,subst_liftPacket,subst_liftTensor,subst_productTable,
    width,modulus,subst_fstT,subst_sndT] using h

#print axioms lift_comm
#print axioms lift_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
