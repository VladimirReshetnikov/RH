import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumOrdinary
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPairing

/-! # Support and sign programs for the original ordinary series

Specialize the signed series at d = 9239. Its final parameter is
the iteration count of the quadratic root. Both programs read
the same number of slots and the same conductor as the sampler. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra

open LeanProofs.IPRA.Analysis.GaussianSignedShell (invertible)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root subst_root)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (accepts pairing subst_accepts subst_pairing)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (size word supported)
open TerminalVacuumUnmovedSeries (series args params reciprocal)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive discriminant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def support : PTm 3 :=
  let L := fstT (fstT (var 2))
  let P := sndT (fstT (var 2))
  let k := sndT (sndT (sndT (var 2)))
  accepts L (phi P) P (root (num 2310) k) (var 1) (var 0)

def exponent : PTm 3 :=
  let L := fstT (fstT (var 2))
  let P := sndT (fstT (var 2))
  let k := sndT (sndT (sndT (var 2)))
  pairing L (phi P) P (root (num 2310) k)
    (fstT (var 0)) (sndT (var 0)) (fstT (var 1)) (sndT (var 1))

theorem support_at (L P y k s w : PTm n) :
    Γ ⊢[PRAAx] inst3 support w s (params L P (num 9239) y k) ≐
      accepts L (phi P) P (root (num 2310) k) s w := by
  ipra_eval [support,params,subst_accepts,subst_root,phi,subst_ap2,PTm.subst_num]

theorem exponent_at (L P y k s w t v : PTm n) :
    Γ ⊢[PRAAx] inst3 exponent (pairT s w) (pairT t v) (params L P (num 9239) y k) ≐
      pairing L (phi P) P (root (num 2310) k) s w t v := by
  ipra_eval [exponent,params,subst_pairing,subst_root,phi,subst_ap2,PTm.subst_num]

theorem selected (L P y k s i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (size support (L*phi P) s (params L P (num 9239) y k))) :
    let w := word support (L*phi P) s (params L P (num 9239) y k) i
    Γ ⊢[PRAAx] le one (accepts L (phi P) P (root (num 2310) k) s w) :=
  le_congr (.eqRefl _) (support_at L P y k s _) (supported hi).andE₂

def nameF := series support exponent

def input (L a b : PTm n) :=
  args L (conductor a b) (num 9239) (a+b+num 3)

theorem inverse (L a b : PTm n) :
    Γ ⊢[PRAAx] invertible nameF (input L a b) :=
  reciprocal support exponent _ _ _ _ (conductor_positive a b) discriminant.andE₁ discriminant.andE₂

theorem inverse_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (invertible nameF (input (var 0) (var 1) (var 2))) :=
  closeUniv 3 (inverse _ _ _)

#print axioms support_at
#print axioms exponent_at
#print axioms selected
#print axioms inverse
#print axioms inverse_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
