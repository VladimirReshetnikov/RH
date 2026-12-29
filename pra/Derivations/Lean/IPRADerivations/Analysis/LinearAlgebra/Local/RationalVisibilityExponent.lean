import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDetectingBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing

/-! # One clearing exponent for the two sides of a split

Take the maximum of the costs of each matrix and its detecting
inverse. The choice uses only the unscaled matrix, its dimensions
and the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalDetectingBlock

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT subst_maxT le_maxT_l le_maxT_r)
open RationalEntryExpansion (cleared of_exponent)
open RationalIndependentColumns (complement subst_complement)
open RationalLocalInversion (clearMatExp subst_clearMatExp)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e P m h : PTm n}

def cost (p P m h : PTm n) :=
  maxT (clearMatExp p P (m*h) (m*h)) (clearMatExp p (invBlock P m h) h h)

def splitCost (p P m h : PTm n) :=
  maxT (cost p P m h) (cost p (complement P (m*h)) m h)

ipra_subst cost [subst_maxT,subst_clearMatExp,subst_invBlock]
ipra_subst splitCost [subst_maxT,subst_cost,subst_complement]

theorem clear_pair (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (cost p P m h) e) :
    Γ ⊢[PRAAx] cleared p e P (m*h) (m*h) ⋏ cleared p e (invBlock P m h) h h :=
  .andI (of_exponent hp (le_trans (le_maxT_l _ _) he)) (of_exponent hp (le_trans (le_maxT_r _ _) he))

theorem clear_both (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (splitCost p P m h) e) :
    let Q := complement P (m*h)
    Γ ⊢[PRAAx] (cleared p e P (m*h) (m*h) ⋏ cleared p e (invBlock P m h) h h) ⋏
      (cleared p e Q (m*h) (m*h) ⋏ cleared p e (invBlock Q m h) h h) :=
  .andI (clear_pair hp (le_trans (le_maxT_l _ _) he)) (clear_pair hp (le_trans (le_maxT_r _ _) he))

#print axioms clear_pair
#print axioms clear_both

end LeanProofs.IPRA.Analysis.RationalDetectingBlock
