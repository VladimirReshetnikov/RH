import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductSum

/-! Compare a filtered sum of transposed edge products with the actual dual column at the reduced order. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_associative multiply_congr multiply_commutative multiply_add multiply_negative add_congr)
open RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_normalize sDivisible_mono sDivisible_congr
  sDivisible_multiply sDivisible_congr_exp)
open LiftDual (integral_of_cleared_agreement pairing pairing_agrees columnAt clearing scaleAt)
open ReplayLinear (commonOrder common_scale_order)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ReplayLinear (needed network tariffsAt)
open SiteRead (unitInput)
open LiftDual (dualMatrix gradedRows)
open MinorSubst (volume)
open TerminalJetExponential (scales)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def transposeColumn (H b d i J l : PTm 1) (G : PTm 2) :=
  let U := volume a.Q b a.m
  let R := network a H (tariffsAt a b) b (unitInput a b)
  columnValue a.p a.degree d U i J l G (dualMatrix a H R U b d)

def columnExpansion (H b D I d i J l V L : PTm 1) (G : PTm 2) :=
  let U := volume a.Q b a.m
  let K := commonOrder a.p d J (jetFunctional d U G)
  validWords a.p a.Q a.r b a.degree V L ⋏
    agreesAt a.p (monus K (needed a b D I d i)) (natCode (transposeColumn a H b d i J l G))
      (multiply (natCode (clearing d U J G)) (wordSum a H b D d i V L))

theorem expansion_integral (H b D I C d i J l V L : PTm 1) (G : PTm 2)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D)
    (sc : Γ ⊢[PRAAx] scales a.p D I C) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (hl : Γ ⊢[PRAAx] lt l a.degree) (eq : Γ ⊢[PRAAx] columnExpansion a H b D I d i J l V L G) :
    let U := volume a.Q b a.m
    let R := network a H (tariffsAt a b) b (unitInput a b)
    let B := dualMatrix a H R U b d
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d i)))
      (LiftDual.pairing d U i G B J (var 0) l)) := by
  intro U R B
  exact column_integral a.p a.degree d U i J l (needed a b D I d i) (wordSum a H b D d i V L) G B
    hp hl (word_sum_integral a H b D I C d i V L hp hI sc hb perm lim eq.andE₁) eq.andE₂

#print axioms expansion_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
