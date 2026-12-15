import IPRADerivations.Algebra.FiniteSeries.RationalRootConvolution
import IPRADerivations.Algebra.FiniteSeries.RationalRootUnit

/-! # Multiplication with a shorter first factor

Use a zero-extended rational input on the left. This includes a singleton
constant multiplied by a polynomial of arbitrary length. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProduct (data subst_data)
open LeanProofs.IPRA.Analysis.RationalPolynomialProductGaussianEmbedding (product product_lookup)
open LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding (padded subst_padded padded_inside)
open LeanProofs.IPRA.Analysis.RationalEulerProduct (coefficient_window window_cell)
open LeanProofs.IPRA.Analysis.RationalSumPadding (paddedBody)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scaledWindow (p k F R S X N L A C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    scaledEntry (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X)
      (var 0) (padded (Syn.shift A) (Syn.shift (succ L)) (var 0)) (entry (Syn.shift C) (var 0)))
omit [Coefficients] in
ipra_subst scaledWindow [Syn.subst_shift,Syn.shift_subst,subst_scaledEntry,subst_padded,subst_entry]

theorem scaled_window_at {p k F R S X N L A C i : PTm n}
    (h : Γ ⊢[PRAAx] scaledWindow p k F R S X N L A C) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i (padded A (succ L) i) (entry C i) := by
  ipra_elim h at i with [hi] using [scaledWindow,subst_scaledEntry,subst_padded,subst_entry]

theorem scaled_window_prefix {p k F R S X N L A C : PTm n}
    (h : Γ ⊢[PRAAx] scaledWindow p k F R S X N L A C) (hl : Γ ⊢[PRAAx] le N (succ L)) :
    Γ ⊢[PRAAx] scaledPrefix p k F R S X N A C := by
  unfold scaledPrefix
  ipra_enter [hi] with [h,hl] using [subst_scaledWindow,subst_scaledEntry,subst_entry]
  exact scaled_entry_congr (padded_inside _ _ _ (le_trans hi hl)).eqSymm (.eqRefl _)
    (scaled_window_at h hi)

variable [ModularCoefficients]

theorem scaled_window_product (p k F R S X A B C D N L M m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledWindow p k F R S X N L A C)
    (hb : Γ ⊢[PRAAx] scaledPrefix p k F R S X N B D)
    (hm : Γ ⊢[PRAAx] lt m N) (hr : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X m (entry (product A B L M) m)
      (entry (jetMul (pw p k) F R S N C D) m) := by
  refine scaled_entry_congr ((product_lookup A B L M m (le_trans hr (le_add_left M L))).eqTrans
    (coefficient_window A B L M m)) (jet_mul_at (pw p k) F R S N C D m hm) ?_
  refine scaled_rational_sum (paddedBody Analysis.RationalPolynomialProductGaussianEmbedding.contributionBody)
    (crossBody jetEntry jetEntry) p k F R S X m (succ m) (pairT (succ L) (data A B M m))
    (crossData (pw p k) F R S C D m) hp ?_
  ipra_enter [hi] with [hp,hq,hF,hR,ha,hb,hm,hr] using
    [subst_prime,subst_scaledPrefix,subst_scaledWindow,subst_scaledEntry,subst_pairT,subst_data,subst_crossData]
  ipra_scope i sh Δ shifting [p,k,F,R,S,A,B,C,D,M,L,m]
  have left := Common.le_of_lt_succ hi
  refine scaled_entry_congr (window_cell A' B' L' M' m' i left hr)
    (convolution_pair_at (pw p' k') F' R' S' C' D' m' i) ?_
  exact scaled_entry_product hp hq hF hR (scaled_window_at ha (lt_of_le_of_lt left hm))
    (scaled_prefix_at hb (lt_of_le_of_lt (Common.monus_le_self m' i) hm)) (eq_add_of_le left)

#print axioms scaled_window_at
#print axioms scaled_window_prefix
#print axioms scaled_window_product

end LeanProofs.IPRA.Algebra.FiniteSeries
