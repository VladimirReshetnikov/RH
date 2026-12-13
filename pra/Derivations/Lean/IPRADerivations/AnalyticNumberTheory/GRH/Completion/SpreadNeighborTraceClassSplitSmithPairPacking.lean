import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithRadii

/-! Use the full product of the two grid sizes for one search.
The inner word runs over the narrower box. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborBox (base)
open SpreadCodedKroneckerDeterminant (integerCells)
open LeanProofs.IPRA.Foundations.FiniteSetExponential
  (pair_eta pair_fst pair_snd pair_lt fst_lt snd_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B c W u v : PTm n}

def volume (c W : PTm n) :=
  capacity (radiusA c) W * capacity (radiusB c) W

def packPair (c W A B : PTm n) :=
  pack (radiusA c) W A * capacity (radiusB c) W + pack (radiusB c) W B

def readA (c W w : PTm n) :=
  grid (radiusA c) W (quo w (capacity (radiusB c) W))

def readB (c W w : PTm n) :=
  grid (radiusB c) W (rem w (capacity (radiusB c) W))

ipra_subst volume [subst_capacity,subst_radiusA,subst_radiusB]
ipra_subst packPair [subst_pack,subst_capacity,subst_radiusA,subst_radiusB]
ipra_subst readA [subst_grid,quo,subst_capacity,subst_radiusA,subst_radiusB]
ipra_subst readB [subst_grid,rem,subst_capacity,subst_radiusB]

theorem capacity_pos (R W : PTm n) : Γ ⊢[PRAAx] le one (capacity R W) := by
  unfold capacity base
  ipra_pos

theorem pack_pair_lt (c W A B : PTm n) :
    Γ ⊢[PRAAx] lt (packPair c W A B) (volume c W) :=
  pair_lt (pack_lt _ _ _) (pack_lt _ _ _)

theorem unpack_pair (s e : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] similitude s e c A B) :
    let N := halfRank s e
    let w := packPair c N A B
    Γ ⊢[PRAAx] same (readA c N w) A N N ⋏ same (readB c N w) B N N := by
  dsimp only [readA,readB,packPair]
  have z := pair_inside s e hc a b h
  have t := Common.pos_of_one_le (capacity_pos (Γ := Γ) (radiusB c) (halfRank s e))
  have l := pack_lt (Γ := Γ) (radiusB c) (halfRank s e) B
  have q := pair_fst (i := pack (radiusA c) (halfRank s e) A) t l
  have r := pair_snd (i := pack (radiusA c) (halfRank s e) A) t l
  ipra_rw [q,r] using [subst_same,subst_grid]
  exact .andI (unpack a z.andE₁) (unpack b z.andE₂)

theorem pair_word_unique (hn : Γ ⊢[PRAAx] le one W)
    (hu : Γ ⊢[PRAAx] lt u (volume c W)) (hv : Γ ⊢[PRAAx] lt v (volume c W))
    (x : Γ ⊢[PRAAx] same (readA c W u) (readA c W v) W W)
    (y : Γ ⊢[PRAAx] same (readB c W u) (readB c W v) W W) :
    Γ ⊢[PRAAx] u ≐ v := by
  have t := Common.pos_of_one_le (capacity_pos (Γ := Γ) (radiusB c) W)
  have q := grid_unique hn (fst_lt t hu) (fst_lt t hv) x
  have r := grid_unique hn (snd_lt t u) (snd_lt t v) y
  exact (pair_eta t u).eqTrans ((congrAdd (congrMul q (.eqRefl _)) r).eqTrans
    (pair_eta t v).eqSymm)

#print axioms capacity_pos
#print axioms pack_pair_lt
#print axioms unpack_pair
#print axioms pair_word_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
