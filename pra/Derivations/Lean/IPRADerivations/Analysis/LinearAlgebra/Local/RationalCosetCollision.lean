import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetCode
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitBox
import IPRADerivations.Core.Pigeonhole

/-! # A pair of digit columns in the same coset

If the congruence kernel has index at most H, two of the words
0 through H have equal labels. The search returns both indices and
integral coordinates of their difference in the kernel basis. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCosetCollision

open_ipra
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)
open RationalCosetCode (label subst_label label_lt difference)
open RationalDigitColumns (column subst_column integer)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLevelBasis (basis subst_basis)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W m q M H : PTm n}

def args (W m q M b : PTm n) := pairT W (pairT (pairT m q) (pairT M b))

def body : PTm 2 :=
  let dims := fstT (sndT (var 1))
  let params := sndT (sndT (var 1))
  label (fstT (var 1)) (fstT dims) (sndT dims) (fstT params)
    (column (fstT dims) (sndT params) (var 0))

def first (W m q M H b : PTm n) := phpI body H (args W m q M b)
def second (W m q M H b : PTm n) := phpJ body H (args W m q M b)

def delta (W m q M H b : PTm n) :=
  RationalCosetCode.delta W m q M (column m b (first W m q M H b))
    (column m b (second W m q M H b))

ipra_subst args
ipra_subst first [phpI,Pigeonhole.firstMatch,phpJ,Search.mu,subst_ap2,subst_pairT,subst_args]
ipra_subst second [phpJ,Search.mu,subst_ap2,subst_args]
ipra_subst delta [RationalCosetCode.subst_delta,subst_column,subst_first,subst_second]

theorem body_at (W m q M b i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (args W m q M b) ≐ label W m q M (column m b i) := by
  unfold args
  ipra_eval [body,subst_label,subst_column]

theorem range (b : PTm n) (iw : Γ ⊢[PRAAx] integerRect W q m)
    (hm : Γ ⊢[PRAAx] le one M) (bound : Γ ⊢[PRAAx] le (weight (basis W m q M) m) H) :
    Γ ⊢[PRAAx] Permutation.rangeAll body H (args W m q M b) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [iw,hm,bound] using [subst_integerRect,subst_weight,subst_basis,subst_args]
  exact lt_congr (body_at _ _ _ _ _ _).eqSymm (.eqRefl _)
    (lt_of_lt_of_le (label_lt iw hm (integer _ _ _)) bound)

theorem collision (b : PTm n) (iw : Γ ⊢[PRAAx] integerRect W q m)
    (hm : Γ ⊢[PRAAx] le one M) (bound : Γ ⊢[PRAAx] le (weight (basis W m q M) m) H) :
    let i := first W m q M H b
    let j := second W m q M H b
    let z := delta W m q M H b
    Γ ⊢[PRAAx] lt i j ⋏ le j H ⋏ integerRect z m one ⋏
      matEq (matSub (column m b i) (column m b j) m one)
        (matMul (basis W m q M) z m m one) m one := by
  intro i j z
  ipra_rcases pigeonhole (range b iw hm bound) as ⟨hi,hj,e⟩
  refine .andI hi (.andI hj (difference iw hm (integer m b i) (integer m b j) ?_))
  exact (body_at W m q M b i).eqSymm.eqTrans (e.eqTrans (body_at W m q M b j))

#print axioms body_at
#print axioms range
#print axioms collision

end LeanProofs.IPRA.Analysis.RationalCosetCollision
