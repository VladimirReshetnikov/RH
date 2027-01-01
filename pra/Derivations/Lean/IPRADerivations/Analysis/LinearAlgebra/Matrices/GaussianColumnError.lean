import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceHeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnResidual
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # Column errors under rectangular left multiplication

The compared columns can occur at different positions in matrices
of different widths. An entry bound for the common left factor and
the length of the inner sum determine the required precision. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReferenceGram (cap subst_cap cap_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B b N s t i j k C D q : PTm n}

theorem close_at (h : Γ ⊢[PRAAx] close A B N j k C D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] distanceBounded (cell A i j) (cell B i k) C D := by
  ipra_elim h at i with [hi] using [close,subst_distanceBounded,subst_cell]

theorem close_denominator {e : PTm n} (eq : Γ ⊢[PRAAx] e ≐ D)
    (h : Γ ⊢[PRAAx] close A B N j k C D) :
    Γ ⊢[PRAAx] close A B N j k C e := by
  ipra_rw [eq] using [subst_close]
  exact h

theorem product_at (Y : PTm n) (hi : Γ ⊢[PRAAx] lt i b)
    (hj : Γ ⊢[PRAAx] lt j s) (hk : Γ ⊢[PRAAx] lt k t)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] close A B N j k C D) :
    Γ ⊢[PRAAx] distanceBounded (cell (rightMap Y A b N s) i j) (cell (rightMap Y B b N t) i k)
      (N*(cap Y b N*C)) D := by
  refine distance_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm
    (right_map_cell _ _ _ _ _ _ _ hi hk).eqSymm (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist (cap Y b N*C) D [hl] with [hd,h,hi] using
    [scalarDot,subst_scalarData,subst_cap,subst_close,one]
  exact distance_congr (scalar_body_at _ _ _ _ _).eqSymm (scalar_body_at _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_mul_left_one hd (cap_at _ _ _ _ _ hi hl) (close_at h hl))

def productPrecision (Y b N q : PTm n) := succ (N*cap Y b N)*q

ipra_subst productPrecision [subst_cap]

theorem productPrecision_pos (Y b N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (productPrecision Y b N q) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) hq

theorem product_close (Y b : PTm n) (hj : Γ ⊢[PRAAx] lt j s) (hk : Γ ⊢[PRAAx] lt k t)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] close A B N j k one (productPrecision Y b N q)) :
    Γ ⊢[PRAAx] close (rightMap Y A b N s) (rightMap Y B b N t) b j k one q := by
  have hd := productPrecision_pos Y b N hq
  have budget : Γ ⊢[PRAAx] le (N*(cap Y b N*one)*q) (one*productPrecision Y b N q) :=
    le_congr (congrMul (congrMul (.eqRefl _) (Common.mul_one_right _)) (.eqRefl _)).eqSymm
      (one_mul _).eqSymm (mul_le_mul_right q (le_succ_self _))
  unfold close
  ipra_enter [hi] with [hj,hk,hq,h,hd,budget] using [subst_distanceBounded,subst_cell,
    subst_rightMap,subst_close,subst_productPrecision,subst_cap,one]
  exact distance_radius_mono _ _ _ _ _ _ hd hq budget (product_at _ hi hj hk hd h)

#print axioms close_at
#print axioms close_denominator
#print axioms product_at
#print axioms subst_productPrecision
#print axioms productPrecision_pos
#print axioms product_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual
