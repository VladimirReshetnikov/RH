import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairPivot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePacketLift
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! The library packets read real integers on every positive
degree label. They satisfy the conjugacy test exactly, so the
supplement does not spend any of the error allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowIndependence (transpose subst_transpose)
open SpreadColumnBasis (lifted subst_lifted primary_column secondary_column lifted_primary lifted_secondary)
open TerminalCrossStack (subst_adjust)
open MetricTactics (distance_refl)
open SpreadColumnBasis (ambient)
open SpreadTranslateStack (stack width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem book_fits (F m L N u i H k G c w X E R : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hn : Γ ⊢[PRAAx] le one N)
    (hg : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R)
    (fit : Γ ⊢[PRAAx] fitsBook H (k*c) w N) :
    let W := pool F m (library L m N) u
    let Y := addressTable W (book L H k G c w) m i c k w G X zero
    Γ ⊢[PRAAx] fits true Y Y (k*c) w E R := by
  dsimp only
  unfold fits fitRow
  ipra_enter [ht,hj] with [hi,hn,hg,hR,fit] using [subst_addressTable,subst_pool,subst_library,
    subst_book,subst_adjust,subst_cell,subst_fitsBook]
  ipra_scope [t,j] sh Δ shifting [F,L,u,X]
  have e := fits_at fit ht hj
  have val := (book_entry F' _ L' _ u' _ _ _ _ _ _ X' t j hi hn hg ht hj e).eqTrans e.andE₁
  exact distance_congr ((point_congr val).eqTrans (point_embed _)).eqSymm val.eqSymm
    (.eqRefl _) (.eqRefl _) (distance_refl hR)

theorem paired_chosen (P P' : PTm 3) (σ : PTm 1) (F m L N u i k G X x c b s v A B H w r E R : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hn : Γ ⊢[PRAAx] le one N)
    (hg : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R)
    (fit : Γ ⊢[PRAAx] fitsBook H (k*c) w N)
    (h : Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v)
    (hr : Γ ⊢[PRAAx] r ≐ rank A v (width b s)) :
    let W := pool F m (library L m N) u
    let J := fun C => chosenPackets C σ b s x c v A B (book L H k G c w) w
    let Y := fun C => addressTable W (stack (ambient σ C) b c s x) m i c k (width b s) G X (width b s)
    (Γ ⊢[PRAAx] fits true (Y P') (Y P) (k*c) (width b s) E R) →
    (Γ ⊢[PRAAx] fits true (addressTable W (J P') m i c k v G X r)
      (addressTable W (J P) m i c k v G X r) (k*c) v E R) := by
  intro W J Y f
  exact paired_lift W _ _ _ _ m i c k G X A B v (width b s) w r E R h hr f
    (book_fits F m L N u i H k G c w X E R hi hn hg hR fit)

#print axioms book_fits
#print axioms paired_chosen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
