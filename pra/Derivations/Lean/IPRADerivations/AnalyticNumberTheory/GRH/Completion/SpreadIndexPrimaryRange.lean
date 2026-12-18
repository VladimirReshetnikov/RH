import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaleShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPrimaryPrices

/-! # A finite range for positive primary costs

Bound the support of the signed costs before changing the filling.
The primary address matrices do not involve the rank or the two
scalar ratios. No address validity assumption is needed here. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMatrixValuation (pivot_nonpositive optimalScale_nonpositive)
open RationalPrimeValuation (value supportBound subst_supportBound)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

namespace TerminalLatticeSample

def packetHorizon (L m P c N G X : PTm n) :=
  supportBound (RationalAddressScale.matrix responseMap L m (pairT P G) (c*G) X N) +
    supportBound (RationalAddressScale.matrix groupMap L m P c G one)

ipra_subst packetHorizon [subst_supportBound,RationalAddressScale.subst_matrix]

theorem packet_nonpositive (k r : PTm n) {L m P c N G X : PTm n} {f b : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] le (packetHorizon L m P c N G X) p)
    (hf : Γ ⊢[PRAAx] zle f (ZT.ofNat zero)) (hb : Γ ⊢[PRAAx] zle b (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle ((packetScales p L m P c N k G X r).projected f b) (ZT.ofNat zero) := by
  have u := pivot_nonpositive (c*G*X*N) m hp (le_trans (le_add_right _ _) big)
  have v := pivot_nonpositive (c*G*one) m hp (le_trans (le_add_left _ _) big)
  dsimp only [packetScales, TerminalIndexStack.PacketExponents.projected, RationalAddressScale.exponent]
  ipra_zle zsl hf + zsl hb + zsl u + zsl v

#print axioms packet_nonpositive

end TerminalLatticeSample

namespace TerminalIndexStack.BasisExponents

open TerminalLatticeSample (packetHorizon packet_nonpositive)

variable (a : Data 1) (L r : PTm 1)

def primaryHorizon :=
  let term (P : PTm 1) := packetHorizon L a.degree P a.classes a.coordinates a.group a.support
  supportBound a.filling + (term a.conjugate + term a.original)

theorem primary_outside (x : PTm n) {z j : ZT n} {d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (big : Γ ⊢[PRAAx] le (scalarAt (primaryHorizon a L) x) p)
    (hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) z)
    (hj : Γ ⊢[PRAAx] zle j (ZT.ofNat zero)) (hd : Γ ⊢[PRAAx] d ≐ zero) :
    Γ ⊢[PRAAx] primaryTests a L r p x z j d := by
  simp only [primaryHorizon, scalarAt, PTm.subst_add, subst_supportBound,
    TerminalLatticeSample.subst_packetHorizon] at big
  have hf := optimalScale_nonpositive (scalarAt a.rows x) (scalarAt a.coordinates x) hp
    (le_trans (le_add_right _ _) big)
  have tail := le_trans (le_add_left _ _) big
  have hj' : Γ ⊢[PRAAx] zle (j + ZT.ofNat d) (ZT.ofNat zero) := by
    ipra_zle zsl hj with -natEq hd
  exact .andI
    (RationalPrimeValuationOrder.zle_trans (packet_nonpositive (scalarAt a.columns x) (scalarAt r x)
      hp (le_trans (le_add_right _ _) tail) hf hj) hz)
    (RationalPrimeValuationOrder.zle_trans (packet_nonpositive (scalarAt a.columns x) (scalarAt r x)
      hp (le_trans (le_add_left _ _) tail) hf hj') hz)

#print axioms primary_outside

end TerminalIndexStack.BasisExponents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
