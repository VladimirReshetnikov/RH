import IPRADerivations.Core.Chain
import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectDigits
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Core.Pigeonhole

/-! # Two powers with the same residue on a specified column

Pack only the d entries of the orbit column. The search for a repeated
key stops at exponent M^d, including the initial power at zero. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalPowerOrbit

open_ipra
open RationalLatticeBox (rectKey subst_rectKey)
open RationalCyclicAction (power subst_power)
open RationalStarAlgebraTraceForm (algCoords subst_algCoords)
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L d x M i j : PTm n}

def residue (L d x M i : PTm n) :=
  rectKey (algCoords (power L d i) x d) d one M

def args (L d x M : PTm n) := pairT (pairT L d) (pairT x M)

def key : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  residue (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

ipra_subst residue [subst_rectKey,subst_algCoords,subst_power]
ipra_subst args

theorem key_at (L d x M i : PTm n) :
    Γ ⊢[PRAAx] inst2 key i (args L d x M) ≐ residue L d x M i := by
  unfold args
  ipra_eval [key,subst_residue]

theorem key_range (L d x : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] Permutation.rangeAll key (pw M d) (args L d x M) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [hm] using [subst_args]
  exact lt_congr (key_at _ _ _ _ _).eqSymm (congrAp2 powF (.eqRefl _) (pw_one _))
    (RationalLatticeBox.rectKey_lt _ _ _ hm)

def first (L d x M : PTm n) := phpI key (pw M d) (args L d x M)
def second (L d x M : PTm n) := phpJ key (pw M d) (args L d x M)

ipra_subst first [phpI,Pigeonhole.firstMatch,phpJ,Search.mu,subst_ap2,subst_pairT,subst_args]
ipra_subst second [phpJ,Search.mu,subst_ap2,subst_args]

theorem collision (L d x : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    let i := first L d x M
    let j := second L d x M
    Γ ⊢[PRAAx] lt i j ⋏ le j (pw M d) ⋏ (residue L d x M i ≐ residue L d x M j) := by
  intro i j
  ipra_rcases pigeonhole (key_range L d x hm) as ⟨hi,hj,e⟩
  exact ipra_and [hi,hj,ipra_chain [(key_at L d x M i).eqSymm,e,key_at L d x M j]]

#print axioms key_at
#print axioms key_range
#print axioms collision

end LeanProofs.IPRA.Analysis.RationalPowerOrbit
