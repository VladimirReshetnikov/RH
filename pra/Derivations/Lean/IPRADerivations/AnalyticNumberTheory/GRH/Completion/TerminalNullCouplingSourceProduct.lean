import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingOuterSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingProducts

/-! Substitute a source monomial into the actual transpose before multiplying by the selected coupling powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (labelRange)
open TerminalJetExponential (scales)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)
open MinorSubst (volume degreeWord)
open ReplayLinear (needed transposeInput tariffsAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceProduct (a : FamilyNetwork n) (H b d A J L r : PTm n) :=
  let M := transposeInput a H (tariffsAt a b) b
  let P := expanded a.p a.degree a.S H M d (slotCount a.Q b) (volume a.Q b a.m) r
  product a.p a.degree a.S H (networkBlocks a H b d A J L) P

def sourceCoordinate (a : FamilyNetwork n) (H b d A J L r l j : PTm n) :=
  entry (coeff (pw a.p (succ H)) a.degree (sourceProduct a H b d A J L r) j) l

theorem source_coordinate_integral (a : FamilyNetwork n) (H b D I C d A J L k c r l j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le d (succ H))
    (hI : Γ ⊢[PRAAx] le I D) (sc : Γ ⊢[PRAAx] scales a.p D I C)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (room : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L + k) d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) r k) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (multiply (unitScale a.p D d L c) (natCode (sourceCoordinate a H b d A J L r l j)))) := by
  have hk := le_trans (le_add_left _ _) room
  exact homogeneous_prefactor_integral a H b D I C d A J L k c _ l j
    hp hl hW ha hc high hI sc hb perm lim room
    (LiftDual.expanded_degree a.p a.degree a.S H _ d _ _ r k w hk)

theorem eval_source_product (a : FamilyNetwork n) (H b d A J L r z : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hd : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L) d) :
    let q := pw a.p (succ H)
    let U := volume a.Q b a.m
    let X := assignment q a.degree (transposeInput a H (tariffsAt a b) b)
      d (slotCount a.Q b) z U
    let V := selectedValues a.p a.degree a.S H X a.Q b a.m a.edges a.forward A L
    let T := liftPacket a.p a.degree a.S H
    Γ ⊢[PRAAx] eval q a.degree (sourceProduct a H b d A J L r) z ≐
      liftMul a.p a.degree a.S H (poweredValues a.p a.degree a.S H (unit T) J V L)
        (monomial a.p a.degree a.S H X (degreeCounts (succ d) r U) U) := by
  intro q U X V T
  have hF := a.positive hp
  refine (eval_product a.p a.degree a.S H (networkBlocks a H b d A J L) _ z hp hF).eqTrans ?_
  refine HeckeColengthResidueAlgebra.product_congr _ _ _ ?_
    (eval_expansion _ _ _ _ _ _ _ _ U z U (le_refl _) hp hF)
  refine eval_block_expansion a.p a.degree a.S H _ J (networkSeries a H b d A L) L z _ V
    hp hF (eval_initial _ _ _ _ _ hp) ?_
  exact selected_evaluates a.p a.degree a.S H _ d _ a.Q b a.m a.edges a.forward A L J
    a.inverse a.r z hp perm ha hd

#print axioms source_coordinate_integral
#print axioms eval_source_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
