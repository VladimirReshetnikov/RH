import IPRADerivations.Algebra.FiniteSeries.RationalRootWordProduct

/-! # A common clearing exponent on an entire rational polynomial

In particular, a linear substitution with integral coefficients needs
no clearing. The exponent can stay zero through all its powers. -/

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
open LeanProofs.IPRA.Analysis.RationalPolynomialProductGaussianEmbedding (product subst_product product_lookup)
open LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding (padded subst_padded padded_inside)
open LeanProofs.IPRA.Analysis.RationalEulerProduct (coefficient_window window_cell)
open LeanProofs.IPRA.Analysis.RationalSumPadding (paddedBody)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def uniformPrefix (p k F R S X t N A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    scaledEntry (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift X) (Syn.shift t) (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0)))
omit [Coefficients] in
ipra_subst uniformPrefix [Syn.subst_shift,Syn.shift_subst,subst_scaledEntry,subst_entry]

theorem uniform_prefix_at {p k F R S X t N A B i : PTm n}
    (h : Γ ⊢[PRAAx] uniformPrefix p k F R S X t N A B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X t (entry A i) (entry B i) := by
  ipra_elim h at i with [hi] using [uniformPrefix,subst_scaledEntry,subst_entry]

variable [ModularCoefficients]

theorem uniform_product_at (p k F R S X A B C D a b N m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] uniformPrefix p k F R S X a N A C)
    (hb : Γ ⊢[PRAAx] uniformPrefix p k F R S X b N B D)
    (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X (a+b) (entry (product A B N N) m)
      (entry (jetMul (pw p k) F R S N C D) m) := by
  refine scaled_entry_congr ((product_lookup A B N N m (le_trans (le_of_lt hm) (le_add_left N N))).eqTrans
    (coefficient_window A B N N m)) (jet_mul_at (pw p k) F R S N C D m hm) ?_
  refine scaled_rational_sum (paddedBody Analysis.RationalPolynomialProductGaussianEmbedding.contributionBody)
    (crossBody jetEntry jetEntry) p k F R S X (a+b) (succ m) (pairT (succ N) (data A B N m))
    (crossData (pw p k) F R S C D m) hp ?_
  ipra_enter [hi] with [hp,hq,hF,hR,ha,hb,hm] using
    [subst_prime,subst_uniformPrefix,subst_scaledEntry,subst_pairT,subst_data,subst_crossData]
  ipra_scope i sh Δ shifting [p,k,F,R,S,A,B,C,D,N,m]
  have left := Common.le_of_lt_succ hi
  have live := lt_of_le_of_lt left hm
  refine scaled_entry_congr (window_cell A' B' N' N' m' i left (le_of_lt hm))
    (convolution_pair_at (pw p' k') F' R' S' C' D' m' i) ?_
  ipra_rw [padded_inside _ _ _ (Common.lt_succ_of_le (le_of_lt live))]
    using [Analysis.RationalArithmetic.subst_multiply,subst_scaledEntry]
  exact scaled_entry_product hp hq hF hR (uniform_prefix_at ha live)
    (uniform_prefix_at hb (lt_of_le_of_lt (Common.monus_le_self m' i) hm)) (.eqRefl _)

theorem uniform_product (p k F R S X A B C D a b N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] uniformPrefix p k F R S X a N A C)
    (hb : Γ ⊢[PRAAx] uniformPrefix p k F R S X b N B D) :
    Γ ⊢[PRAAx] uniformPrefix p k F R S X (a+b) N (product A B N N) (jetMul (pw p k) F R S N C D) := by
  unfold uniformPrefix
  ipra_enter [hm] with [hp,hq,hF,hR,ha,hb] using
    [subst_prime,subst_uniformPrefix,subst_scaledEntry,subst_product,subst_jetMul,subst_entry]
  exact uniform_product_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ha hb hm

#print axioms uniform_prefix_at
#print axioms uniform_product_at
#print axioms uniform_product

end LeanProofs.IPRA.Algebra.FiniteSeries
