import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPairPacking

/-! A map between the two neighbors gives a bounded word.
Restoring a word is injective on the entire search interval,
independently of the arithmetic test. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells_congr_same canonicalCells_of_integerCells)
open GaussianMatrixTransport (transport_mid)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open SpreadCodedTraceFamily
  (codedRealify_canonical codedRealify_inj codedRealify_congr unrealify0 unrealify1)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l X u v : PTm n}

def mapWord (s e p k q l X : PTm n) :=
  let W := halfRank s e
  let U := cleared s e p k q l X
  packPair (p*q) W (unrealify0 U W) (unrealify1 U W)

def candidate (s e p k q l w : PTm n) :=
  let W := halfRank s e
  restorePair s e p k q l (readA (p*q) W w) (readB (p*q) W w)

def passes (s e p k q l w : PTm n) :=
  let W := halfRank s e
  admissible s e p k q l (readA (p*q) W w) (readB (p*q) W w)

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem map_word (x : Γ ⊢[PRAAx] maps s e p k q l X) :
    let w := mapWord s e p k q l X
    let W := halfRank s e
    let N := width s e
    Γ ⊢[PRAAx] lt w (volume (p*q) W) ⋏ passes s e p k q l w ⋏
      same (candidate s e p k q l w) X N N := by
  intro w W N
  let A := readA (p*q) W w
  let B := readB (p*q) W w
  have a := le_trans (le_succ_self one) hp.andE₁
  have b := le_trans (le_succ_self one) hq.andE₁
  dsimp only [maps] at x
  ipra_rcases x as ⟨t,f,g⟩
  have y := neighbor_similitude s e a hk b hl t f g
  have z := unpack_pair s e (Common.one_le_mul _ _ a b) y.andE₁ y.andE₂.andE₁ y.andE₂.andE₂.andE₂
  have r := codedRealify_congr z.andE₁ z.andE₂
  have cm := trace_similitude s e (p*q) A B (chain y.andE₂.andE₂.andE₁ (flip r))
    (between_first s e p k b hl f)
  have d : Γ ⊢[PRAAx] same (candidate s e p k q l w) X N N :=
    chain (transport_mid _ _ (matScale_congr (.eqRefl _) r)) (recovered_pair s e a hk b hl t f g)
  have o := integerCells_congr_same d t
  exact .andI (pack_pair_lt _ _ _ _) (.andI
    (.andI (grid_integer _ _ _) (.andI (grid_integer _ _ _) (.andI cm
      (.andI (matIntegral_of_integerCells hp o) (matIntegral_of_integerCells hq o))))) d)

theorem candidate_unique (hu : Γ ⊢[PRAAx] lt u (volume (p*q) (halfRank s e)))
    (hv : Γ ⊢[PRAAx] lt v (volume (p*q) (halfRank s e)))
    (h : Γ ⊢[PRAAx] same (candidate s e p k q l u) (candidate s e p k q l v)
      (width s e) (width s e)) : Γ ⊢[PRAAx] u ≐ v := by
  let W := halfRank s e
  have a := le_trans (le_succ_self one) hp.andE₁
  have b := le_trans (le_succ_self one) hq.andE₁
  have r (w : PTm n) := cleared_recover s e a hk b hl
    (codedRealify_canonical (readA (p*q) W w) (readB (p*q) W w) W)
  have d := chain (flip (r u))
    (chain (matScale_congr (.eqRefl _) (transport_mid _ _ h)) (r v))
  have z := codedRealify_inj (canonicalCells_of_integerCells (grid_integer _ _ _))
    (canonicalCells_of_integerCells (grid_integer _ _ _)) (canonicalCells_of_integerCells (grid_integer _ _ _))
    (canonicalCells_of_integerCells (grid_integer _ _ _)) d
  exact pair_word_unique (half_pos s e) hu hv z.andE₁ z.andE₂

#print axioms map_word
#print axioms candidate_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
