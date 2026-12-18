import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryRamanujan
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryClassSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedRank

/-! # The rational packet for unit exponents

Scale the signed transform by its alternating degree divided by N.
Its identity value is K times the degree squared, and its exact
squared norm is the group order times that value, for N K = φ(p^N−1). -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field belongs reciprocal transportIndex survivors)
open LeanProofs.IPRA.Combinatorics.FrameMoments (alternatingProduct subst_alternatingProduct)
open LeanProofs.IPRA.Analysis
open RationalSignedPairing (squares)
open GaussianRationalSyntheticBounds (natCode)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W : PTm 2} {p N z K B g : PTm n}

def packet (D W : PTm 2) := RationalSignedScale.scaled (transform D W)

def packetData (p N z : PTm n) :=
  RationalSignedScale.data (alternatingProduct p (pred N)) N (arguments p N z)

ipra_subst packetData [RationalSignedScale.subst_data,subst_alternatingProduct,subst_arguments]

theorem period_pos (hf : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] le one (size p N) :=
  Common.one_le_monus_of_lt _ _ (lt_of_lt_of_le hf.andE₁ (le_base_pw hf.andE₂.andE₁))

theorem packet_origin (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] labels D W p N z)
    (a : Γ ⊢[PRAAx] phi (size p N) ≐ N*K) :
    Γ ⊢[PRAAx] inst2 (packet D W) zero (packetData p N z) ≐ natCode (mass p N K) :=
  RationalSignedScale.at_nat hf.andE₂.andE₁ (scaled_origin hf.andE₂.andE₁ (period_pos hf) h a)

theorem packet_norm (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] labels D W p N z)
    (a : Γ ⊢[PRAAx] phi (size p N) ≐ N*K) :
    Γ ⊢[PRAAx] squares (packet D W) (survivors p N one) (packetData p N z) ≐
      natCode (survivors p N one * mass p N K) :=
  RationalSignedScale.squares_nat hf.andE₂.andE₁ (scaled_norm hf.andE₂.andE₁ (period_pos hf) h a)

theorem packet_class (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] components D W p N z)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hg : Γ ⊢[PRAAx] lt g (survivors p N one)) :
    Γ ⊢[PRAAx] inst2 (packet D W) (transportIndex p N one (reciprocal p N one B) B g) (packetData p N z) ≐
      inst2 (packet D W) g (packetData p N z) :=
  RationalSignedScale.at_equal _ hf.andE₂.andE₁ (transform_class_at _ hf h hb hg)

theorem packet_budget (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] labels D W p N z)
    (a : Γ ⊢[PRAAx] phi (size p N) ≐ N*K) :
    Γ ⊢[PRAAx] RationalTranslatedRank.budget (packet D W) (survivors p N one) (packetData p N z) (mass p N K) :=
  .andI (RationalDivision.rationalEq_of_eq (packet_origin hf h a))
    (RationalPositiveDefiniteInverse.rationalLE_of_rationalEq_right
      (RationalDivision.rationalEq_of_eq (packet_norm hf h a)) (RationalArgmin.reflexive _))

#print axioms packet_class
#print axioms packet_budget

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
