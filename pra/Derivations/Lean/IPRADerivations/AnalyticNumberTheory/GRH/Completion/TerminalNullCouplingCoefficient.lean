import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTransfer

/-! Within the degree cutoff the full output allowance applies to the coefficient itself, with no support test. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral integral_add)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open GaussianRationalSyntheticBounds (natCode)
open TerminalFillingKronecker (labelRange)
open TerminalJetExponential (scales)
open ReplayLinear (needed)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem network_coefficient_integral (a : FamilyNetwork n) (H b D I C d A J L R c B l j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le (scaleLoss a.p D d L) (succ H))
    (hI : Γ ⊢[PRAAx] le I D) (sc : Γ ⊢[PRAAx] scales a.p D I C)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (hd : Γ ⊢[PRAAx] le (networkDegree a b A J L R) d) :
    let P := networkPolynomial a H b d A J L R B
    let x := natCode (entry (coeff (pw a.p (succ H)) a.degree P j) l)
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (multiply (unitScale a.p D d L c) x)) := by
  intro P x
  have h := scaled_coefficient_integral a H b D I C d A J L R c B l j
    hp hl hW ha hc high hI sc hb perm lim
  exact integral_congr _ (RationalAlgebra.multiply_congr (.eqRefl _)
    (onTarget_hit d _ j j _ hd (.eqRefl _))).eqSymm h

#print axioms network_coefficient_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
