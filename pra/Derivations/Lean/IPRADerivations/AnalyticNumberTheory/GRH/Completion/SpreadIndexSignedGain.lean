import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistGain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredPair

/-! # Signed lattice contribution to the twisted norm

Test the coefficient maps on the original selected matrix. The two
changed polynomial blocks can use its local inverse, retaining all
positive Smith orders in the twisted determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 24100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalLocalLattice (rowLatticeVal)
open RationalMeasuredLattice (localInverse weighted_mixed paired_floor)
open RationalPrimeValuation (nonzero value)
open TerminalCorrectedGram (Data)
open TerminalIndexSplit (scalar)
open TerminalIndexStack (comparisons columnTests mixed_identity)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

theorem signed_gain (p k W L d A B X Y E F : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hk : Γ ⊢[PRAAx] le k a.columnCount) (hn : Γ ⊢[PRAAx] nonzero (a.q k))
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) (rank : Γ ⊢[PRAAx] fullColumns W L k)
    (cmp : Γ ⊢[PRAAx] comparisons a d A B X Y)
    (cols : Γ ⊢[PRAAx] columnTests a p (scalar p (-w)) W L k d A B X Y E F) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*a.degree) * (ZT.ofNat k*w + rowLatticeVal p W L k))
      (value p (a.q k)) := by
  have eq := mixed_identity a k d A B (localInverse p W L k) X Y hm hk hw cmp.andE₁ cmp.andE₂
  unfold columnTests at cols
  ipra_rcases cols as ⟨field,left,right,auxL,auxR⟩
  have pair := weighted_mixed hp rank hk hw field left right auxL auxR
  exact paired_floor (d := d) w hp rank hm hk (a.input_at k hm).andE₂.andE₂ hn pair eq

theorem gain_of_signed (p k c W L : PTm n) (t w : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (two*a.degree) * (ZT.ofNat k*w + rowLatticeVal p W L k))
      (value p (a.q k)))
    (fee : Γ ⊢[PRAAx] zle (ZT.ofNat k*t - ZT.ofNat c) (ZT.ofNat k*w + rowLatticeVal p W L k)) :
    Γ ⊢[PRAAx] gain a p k c t := by
  unfold gain
  ipra_zle zsl h + 𝔞 (two*a.degree) * zsl fee

#print axioms signed_gain
#print axioms gain_of_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
