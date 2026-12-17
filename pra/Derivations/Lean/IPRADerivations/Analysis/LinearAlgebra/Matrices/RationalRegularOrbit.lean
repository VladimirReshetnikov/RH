import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularSpan
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCartesianPermutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugation
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit

/-! # Two-sided translates of a rational seed matrix

Column (tN+a)N+b evaluates seed t at a⁻¹ i b. We use two inverse
translations, first i⁻¹a and then (i⁻¹a)⁻¹b. The column space is
defined even for an empty or dependent family of seeds. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (permutation total args total_pos permutes_ranks permutation_zero zero_product
    permutation_difference permutation_compose conjugation conjugation_relative conjugation_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalPermutationSum (boundedRange range_at inverse_at)
open RationalIndependentColumns (selectedProjector selectedRank)
open RationalMatrixAlgebra (identityMat subst_identityMat cell_congr)
open RationalMatrixTraceAndProjectors (subst_metricProjector)
open RationalOrthogonalBasis (subst_absorbBasis subst_absorbRank)
open RationalPermutationSum (cartesian cartesianData cartesian_at subst_cartesianData copies copies_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f N r i j t a b g : PTm n}

def orbitIndex (u i a b : PTm n) :=
  inst2 (permutation true) b (pairT (inst2 (permutation true) a (pairT i u)) u)

def orbitEntry (S N u i j : PTm n) :=
  cell S (orbitIndex u i (rem (quo j N) N) (rem j N)) (quo (quo j N) N)

private def orbitBody : PTm 3 :=
  orbitEntry (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def orbit (S N r u : PTm n) :=
  table orbitBody N (r*N*N) (pairT S (pairT N u))

def ideal (S N r u : PTm n) :=
  selectedProjector (identityMat N) (orbit S N r u) N (r*N*N)

ipra_subst orbitIndex [subst_inst2]
ipra_subst orbitEntry [subst_cell,subst_orbitIndex,quo,rem,subst_ap2]
ipra_subst orbit [subst_table]
ipra_subst ideal [selectedProjector,selectedRank,subst_identityMat,subst_metricProjector,
  subst_absorbBasis,subst_absorbRank,subst_orbit]

theorem orbit_at (S u : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j (r*N*N)) :
    Γ ⊢[PRAAx] cell (orbit S N r u) i j ≐ orbitEntry S N u i j := by
  refine (table_lookup orbitBody _ _ _ _ _ hi hj).eqTrans ?_
  simp only [orbitBody,subst_orbitEntry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_orbitEntry]

theorem orbit_packed (S u : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (ht : Γ ⊢[PRAAx] lt t r)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] cell (orbit S N r u) i ((t*N+a)*N+b) ≐ cell S (orbitIndex u i a b) t := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have a' := BlockSum.qr_block (i := t) pos ha
  have b' := BlockSum.qr_block (i := t*N+a) pos hb
  refine (orbit_at S u hi (Order.mul_add_lt_mul (Order.mul_add_lt_mul ht ha) hb)).eqTrans ?_
  unfold orbitEntry
  ipra_rw [b'.andE₁,b'.andE₂,a'.andE₁,a'.andE₂] using [subst_cell,subst_orbitIndex]

def orbitData (N x y : PTm n) := cartesianData N (pairT N x) y

ipra_subst orbitData [subst_cartesianData]

theorem orbit_move (S u : PTm n) {α β : PTm 2} {x y : PTm n}
    (ha : Γ ⊢[PRAAx] boundedRange α N x) (hb : Γ ⊢[PRAAx] boundedRange β N y)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j (r*N*N)) :
    let a := rem (quo j N) N
    let b := rem j N
    let t := quo (quo j N) N
    Γ ⊢[PRAAx] cell (orbit S N r u) i (inst2 (cartesian (copies α) β) j (orbitData N x y)) ≐
      cell S (orbitIndex u i (inst2 α a x) (inst2 β b y)) t := by
  intro a b t
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have h := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have ht := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) h)
  have e := (cartesian_at (Γ := Γ) (copies α) β j N (pairT N x) y).eqTrans
    (congrAdd (congrMul (copies_at _ _ _ _) (.eqRefl _)) (.eqRefl _))
  exact (cell_congr (.eqRefl _) (.eqRefl _) e).eqTrans (orbit_packed S u hi ht
    (range_at _ _ _ _ ha (div_mod_at pos).andE₂) (range_at _ _ _ _ hb (div_mod_at pos).andE₂))

theorem orbitIndex_zero (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] orbitIndex (args q p d f) i zero zero ≐ i := by
  have hz := total_pos d f hq hp
  have inv := inverse_at _ _ _ _ _ (permutes_ranks hq hp (g := zero) hz).andE₂.andE₂.andE₁ hi
  exact (conjugation_relative i zero _).eqSymm.eqTrans ((conjugation_at hq hp hz hi).eqTrans
    ((congrInst2 _ ((permutation_zero hq hp hi).eqTrans (zero_product hq hp hi).eqSymm)
      (.eqRefl _)).eqTrans inv))

theorem orbitIndex_left (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (ha : Γ ⊢[PRAAx] lt a (total q p d f)) (b : PTm n) :
    let u := args q p d f
    let L := fun j => inst2 (permutation true) j (pairT g u)
    Γ ⊢[PRAAx] orbitIndex u (L i) (L a) b ≐ orbitIndex u i a b :=
  congrInst2 _ (.eqRefl _) (Common.congrPairT (permutation_difference true hq hp hg hi ha) (.eqRefl _))

theorem orbitIndex_conjugate (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (ha : Γ ⊢[PRAAx] lt a (total q p d f)) (hb : Γ ⊢[PRAAx] lt b (total q p d f)) :
    let u := args q p d f
    let L := fun j => inst2 (permutation true) j (pairT g u)
    Γ ⊢[PRAAx] orbitIndex u (inst2 conjugation i (pairT g u)) (L a) (L b) ≐ orbitIndex u i a b := by
  intro u L
  have pi := permutes_ranks hq hp hi
  have e := (orbitIndex_left hq hp hg (range_at _ _ _ _ pi.andE₁ hg) ha (L b))
  refine (congrInst2 _ (.eqRefl _) (Common.congrPairT (congrInst2 _ (.eqRefl _)
    (Common.congrPairT (conjugation_at hq hp hg hi) (.eqRefl _))) (.eqRefl _))).eqTrans (e.eqTrans ?_)
  exact (congrInst2 _ (.eqRefl _) (Common.congrPairT (permutation_compose hq hp hi hg ha)
    (.eqRefl _))).eqTrans (permutation_difference true hq hp hg (range_at _ _ _ _ pi.andE₂.andE₁ ha) hb)

#print axioms orbit_move
#print axioms orbitIndex_zero
#print axioms orbitIndex_conjugate

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
