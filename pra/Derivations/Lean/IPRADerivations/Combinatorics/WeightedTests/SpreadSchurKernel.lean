import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurBox
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurPlace
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurNormalization
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurWeights

/-! # From bounds at the individual places to one orbit mass

The product of the squared minor norms controls the global minor,
including the top-cell correction T. The frame box fits in one
quarter of the exponent budget. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M b j k f h d v A B U V I J m R D : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {tag addr W K F G X Y : PTm 2} {N L z a p q c t l H T Z : PTm n}

theorem kernel_weights
    (hb : Γ ⊢[PRAAx] le two b) (hn : Γ ⊢[PRAAx] le one t)
    (hi : Γ ⊢[PRAAx] le (j+one) t) (hl : Γ ⊢[PRAAx] le l t)
    (hN : Γ ⊢[PRAAx] le H (pw b (num 60*t)))
    (hk : Γ ⊢[PRAAx] le (num 540*pw t (num 3)) k)
    (tags : Γ ⊢[PRAAx] covers tag N (pw I k) z) (grid : Γ ⊢[PRAAx] covers addr N L a)
    (packing : Γ ⊢[PRAAx] bounded tag addr W K N (pw I k) L z a p q D B)
    (hd : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le one (ap2 (prodF G) f c))
    (sum : Γ ⊢[PRAAx] le (ap2 (prodF G) f c*ap2 (sumF K) L q) (A*ap2 (prodF F) f c))
    (hy : Γ ⊢[PRAAx] le one (ap2 (prodF Y) f c)) (hx : Γ ⊢[PRAAx] le one Z)
    (ht : Γ ⊢[PRAAx] le one T) (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (minor : Γ ⊢[PRAAx] le (Z*pw T (two*f)*ap2 (prodF Y) f c) (ap2 (prodF X) f c))
    (perPlace : Γ ⊢[PRAAx] places F G X Y f c M b (box b t H j l) T j k)
    (cost : Γ ⊢[PRAAx] le (pw (B*A) (num 4)*pw b (k*f)) (pw (U*d*D) (num 4))) :
    Γ ⊢[PRAAx] massBound M b j k f Z d U I (ap2 (sumF W) N p) := by
  have kernel := normalize hy hx ht even minor (place_product perPlace)
  refine weights tags grid packing hd hw sum kernel ?_
  apply PowerTactics.pt_le_of_pw_le_pw (by ipra_le! : Γ ⊢[PRAAx] le one (num 4))
  exact le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_left (pw (B*A) (num 4)) (box_bound f hb hn hi hl hN hk))) cost

#print axioms kernel_weights

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
