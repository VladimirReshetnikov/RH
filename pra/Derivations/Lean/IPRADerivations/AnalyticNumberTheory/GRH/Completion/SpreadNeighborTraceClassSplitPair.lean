import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitLabels

/-! Two actual place matrices at a split prime. The second uses the inverse roots, and its product with the transpose of the first has the required cyclotomic metric modulo p². -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.Analysis
open SpreadNeighborCyclotomic (offset subst_offset powerBasis form)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label below increasing)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts)
open GaussianPolynomialDeterminantTerms (cell)
open Totient (phi)

def node (p q t : PTm n) := wave p q (label q t)
def forward (p q t i : PTm n) := pw (node p q t) i
def backward (p q t j : PTm n) := pw (node p q t) (pred q*j)

def product (p q t i j : PTm n) := forward p q t i * backward p q t j
def productBody : PTm 2 :=
  product (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)
    (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def pairing (p q i j : PTm n) :=
  ap2 (sumF productBody) (phi q) (pairT (pairT p q) (pairT i j))

ipra_subst node [subst_wave,subst_label]
ipra_subst forward [subst_node]
ipra_subst backward [subst_node]
ipra_subst product [subst_forward,subst_backward]
ipra_subst pairing [phi]

theorem product_at (p q t i j : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody t (pairT (pairT p q) (pairT i j)) ≐
      forward p q t i * backward p q t j := by
  change Γ ⊢[PRAAx] _ ≐ product p q t i j
  ipra_eval [productBody,subst_product]

theorem inverse (p q t i j : PTm n) :
    Γ ⊢[PRAAx] forward p q t i * backward p q t j ≐ pw (wave p q (offset q i j)) (label q t) := by
  unfold forward backward node offset wave
  ipra_rw [← pw_add,pw_pow (root p q) (label q t) _,pw_pow (root p q) _ (label q t),mul_comm (label q t) _]

theorem pairing_trace (p q i j : PTm n) :
    Γ ⊢[PRAAx] pairing p q i j ≐ trace q (wave p q (offset q i j)) := by
  refine Prf.eqTrans ?_ (compact_trace _ _)
  unfold pairing compact
  apply sum_congr_bounded
  ipra_enter [_ht] using [subst_wave,subst_offset,phi]
  exact (product_at _ _ _ _ _).eqTrans ((inverse _ _ _ _ _).eqTrans (compact_at _ _ _).eqSymm)

theorem separated (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] neg (rem (node p q i) p ≐ rem (node p q j) p) := by
  have e := increasing q i j hi hj
  exact .impI ((Common.ne_of_lt e).wk.impE (distinct hp.wk hq.wk ap.wk
    (below _ _ (lt_of_lt_of_le hi (le_of_lt hj))).wk (below _ _ hj).wk .hyp0))

theorem metric (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    let k := offset q i j
    Γ ⊢[PRAAx] cell (form (powerBasis q)) i j ≐
      signed (pairing p q i j + p*p*correctionPlus p q k) (p*p*correctionMinus p q k) :=
  (split_cell hp hq ap hi hj).eqTrans
    (signed_congr_parts (congrAdd (pairing_trace p q i j).eqSymm (.eqRefl _)) (.eqRefl _))

#print axioms metric
#print axioms separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
