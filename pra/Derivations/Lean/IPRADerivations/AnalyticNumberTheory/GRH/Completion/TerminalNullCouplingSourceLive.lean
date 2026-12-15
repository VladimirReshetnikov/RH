import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualEstimate

/-! A full-degree output supplies the required width. With no slots its degree is zero, so the common scale is already integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_add)
open RationalAlgebra (multiply_add multiply_congr)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange subst_labelRange totalDegree substitutedExponent)
open TerminalJetExponential (scales)
open ReplayLinear (needed transposeInput tariffsAt)
open RationalAlgebra (multiply_associative)
open MinorSubst (volume subst_volume degreeWord)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem live_residue_integral (a : FamilyNetwork n) (H b D I C d A J L k c r l j x : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (deg : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐ d)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le d (succ H))
    (hI : Γ ⊢[PRAAx] le I D) (sc : Γ ⊢[PRAAx] scales a.p D I C)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (room : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L + k) d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) r k)
    (e : Γ ⊢[PRAAx] rem x (pw a.p d) ≐ rem (sourceCoordinate a H b d A J L r l j) (pw a.p d)) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (multiply (unitScale a.p D d L c) (natCode x))) := by
  ipra_cases (zero_or_succ (a.Q*b)) as [hz,pos] with
    [hp,hl,deg,ha,hc,high,hI,sc,hb,perm,lim,room,w,e]
  · have empty := (congrMul (congrMul hz (.eqRefl b)) (.eqRefl b)).eqTrans
      ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))
    have hd := deg.eqSymm
    ipra_rw [empty,degree_zero] at hd using [totalDegree,subst_degreeCounts]
    have dbl := coupling_length_double a.p d (chosenExponents a.edges A L) J L hp
      (le_trans (le_add_right _ _) room)
    have loss := scale_loss_degree a.p D d L hp sc.andE₁ dbl
    have paid := RationalPrimeDivisibility.integral_raise a.p _ (needed a b D I d j) _ hp
      (le_trans (le_congr (.eqRefl _) hd loss) (zero_le _)) (unit_scale_net a.p D d L c hp hc)
    exact integral_congr _ (multiply_associative _ _ _).eqSymm
      (RationalDeterminantPrimeIntegral.integral_multiply _ _ _ hp paid (VectorJet.nat_integral _ _ hp))
  have width := Common.one_le_mul _ _ (Common.one_le_of_pos pos)
    (pw_one_le (Common.one_le_succ d) (slotCount a.Q b))
  exact source_residue_integral a H b D I C d A J L k c r l j x
    hp hl width ha hc high hI sc hb perm lim room w e

#print axioms live_residue_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
