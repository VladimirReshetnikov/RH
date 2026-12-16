import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurKernel
import IPRADerivations.Foundations.GridTotals

/-! # Estimate a product grid from one sum bound for each place

The local kernel may vary with the place. The common grid size
allows zero padding for smaller grids. Each local scale is retained
in the final cost. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M b j k f h d v A B U V I J m R D : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {tag addr W K F G X Y C : PTm 2} {N z a p q c t l H T Z : PTm n}

open LeanProofs.IPRA.Foundations.Grid (weight costs total_bound)

theorem grid_weights
    (hb : Γ ⊢[PRAAx] le two b) (hn : Γ ⊢[PRAAx] le one t)
    (hi : Γ ⊢[PRAAx] le (j+one) t) (hl : Γ ⊢[PRAAx] le l t)
    (hN : Γ ⊢[PRAAx] le H (pw b (num 60*t)))
    (hk : Γ ⊢[PRAAx] le (num 540*pw t (num 3)) k)
    (tags : Γ ⊢[PRAAx] covers tag N (pw I k) z) (grid : Γ ⊢[PRAAx] covers addr N (pw m f) a)
    (packing : Γ ⊢[PRAAx] bounded tag addr W (weight K) N (pw I k) (pw m f) z a p
      (pairT f (pairT m q)) D B)
    (hd : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le one (ap2 (prodF G) f c))
    (hm : Γ ⊢[PRAAx] le one m) (localSums : Γ ⊢[PRAAx] costs K F G C f m q c)
    (hy : Γ ⊢[PRAAx] le one (ap2 (prodF Y) f c)) (hx : Γ ⊢[PRAAx] le one Z)
    (ht : Γ ⊢[PRAAx] le one T) (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (minor : Γ ⊢[PRAAx] le (Z*pw T (two*f)*ap2 (prodF Y) f c) (ap2 (prodF X) f c))
    (perPlace : Γ ⊢[PRAAx] places F G X Y f c M b (box b t H j l) T j k)
    (cost : Γ ⊢[PRAAx] le (pw (B*ap2 (prodF C) f c) (num 4)*pw b (k*f)) (pw (U*d*D) (num 4))) :
    Γ ⊢[PRAAx] massBound M b j k f Z d U I (ap2 (sumF W) N p) :=
  kernel_weights hb hn hi hl hN hk tags grid packing hd hw (total_bound hm localSums)
    hy hx ht even minor perPlace cost

#print axioms grid_weights

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
