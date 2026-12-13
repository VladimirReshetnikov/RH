import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactors
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison

/-! Independent rational upper bounds for a coded list of scalar factors.
The signed valuation sum and logarithmic bound use the same rational determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr qone_bounded)
open RationalGaussianEmbedding (embed embed_one embed_equal embed_congr subst_embed)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ determinant)
open RationalMonicSplitPlaceComparison (diagonal diagonalProduct subst_diagonalProduct
  diagonal_determinant diagonal_determinant_valuation diagonal_product_valuation nonzeroEntries)
open TerminalRateCeiling (under)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def reader : PTm 2 := entry (var 1) (var 0)

def capProduct (U m : PTm n) := ap2 (prodF reader) m U
ipra_subst capProduct

def factorCaps (S U V m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  le one (entry (Syn.shift V) (var 0)) ⋏ bounded (embed (entry (Syn.shift S) (var 0)))
    (entry (Syn.shift U) (var 0)) (entry (Syn.shift V) (var 0)))
ipra_subst factorCaps [Syn.subst_shift,Syn.shift_subst]

private def capLaw (S U V m : PTm n) := le one (capProduct V m) ⋏
  bounded (embed (diagonalProduct S m)) (capProduct U m) (capProduct V m)
ipra_subst capLaw

private theorem read_at (i x : PTm n) : inst2 reader i x = entry x i := by
  simp only [reader,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem cap_step (U i : PTm n) :
    Γ ⊢[PRAAx] capProduct U (succ i) ≐ capProduct U i * entry U i := by
  rw [← read_at]
  exact prod_succ reader i U

private theorem next (S U V i : PTm n) (prev : Γ ⊢[PRAAx] capLaw S U V i)
    (step : Γ ⊢[PRAAx] le one (entry V i) ⋏ bounded (embed (entry S i)) (entry U i) (entry V i)) :
    Γ ⊢[PRAAx] capLaw S U V (succ i) := by
  have d := product_succ (Γ := Γ) reader i S
  rw [read_at] at d
  exact .andI (le_congr (.eqRefl _) (cap_step V i).eqSymm
      (Common.one_le_mul _ _ prev.andE₁ step.andE₁))
    (bound_congr (embed_congr d).eqSymm (cap_step U i).eqSymm (cap_step V i).eqSymm
      (factor_cap _ _ _ _ _ _ prev.andE₁ step.andE₁ prev.andE₂ step.andE₂))

theorem finite_cap (S U V m : PTm n) (caps : Γ ⊢[PRAAx] factorCaps S U V m) :
    Γ ⊢[PRAAx] le one (capProduct V m) ⋏
      bounded (embed (diagonalProduct S m)) (capProduct U m) (capProduct V m) := by
  change Γ ⊢[PRAAx] capLaw S U V m
  ipra_induct_upto m (⟨le_QF _ _,le_QF _ _⟩) using [subst_capLaw]
  · exact .andI (le_congr (.eqRefl _) (prod_zero reader V).eqSymm (le_refl one))
      (bound_congr ((embed_congr (product_zero reader S)).eqTrans embed_one).eqSymm
        (prod_zero reader U).eqSymm (prod_zero reader V).eqSymm qone_bounded)
  · ipra_step [ih,hi] with [caps] using [subst_capLaw,subst_factorCaps]
    refine next _ _ _ _ ih ?_
    ipra_elim caps at (var 0) with [hi] using [factorCaps]

theorem determinant_cap (S U V m : PTm n) (caps : Γ ⊢[PRAAx] factorCaps S U V m) :
    Γ ⊢[PRAAx] bounded (embed (determinant (diagonal S m) m)) (capProduct U m) (capProduct V m) :=
  bound_congr (embed_equal _ _ (diagonal_determinant S m)).eqSymm (.eqRefl _) (.eqRefl _)
    (finite_cap S U V m caps).andE₂

variable {Δ : List (Fm PTm 1)}

theorem log_of_list (S U V m k D : PTm 1) (a : ZT 1)
    (hd : Δ ⊢[PRAAx] le one D) (hs : Δ ⊢[PRAAx] nonzeroEntries S m)
    (caps : Δ ⊢[PRAAx] factorCaps S U V m)
    (rate : Δ ⊢[PRAAx] under (capProduct U m) (capProduct V m) D a) :
    Δ ⊢[PRAAx] logBound (diagonalProduct S m) k D (ZT.ofNat k*a) :=
  log_of_cap _ _ _ _ _ _ hd (diagonal_product_valuation two S m PhiLower.prime_two hs).andE₁
    (finite_cap S U V m caps).andE₂ rate

theorem log_of_diagonal (S U V m k D : PTm 1) (a : ZT 1)
    (hd : Δ ⊢[PRAAx] le one D) (hs : Δ ⊢[PRAAx] nonzeroEntries S m)
    (caps : Δ ⊢[PRAAx] factorCaps S U V m)
    (rate : Δ ⊢[PRAAx] under (capProduct U m) (capProduct V m) D a) :
    Δ ⊢[PRAAx] logBound (determinant (diagonal S m) m) k D (ZT.ofNat k*a) :=
  log_of_cap _ _ _ _ _ _ hd (diagonal_determinant_valuation two S m PhiLower.prime_two hs).andE₁
    (determinant_cap S U V m caps) rate

#print axioms finite_cap
#print axioms determinant_cap
#print axioms log_of_list
#print axioms log_of_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
